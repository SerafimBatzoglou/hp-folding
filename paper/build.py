"""Build a portable PDF and check the presentation and local cross-references."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

BASE = Path(__file__).resolve().parent
SOURCE, OUT, TEMP = BASE/"source", BASE/"output", BASE/"tmp"
PDF = OUT/"pdf/hp-folding.pdf"


def run(cmd, **kwargs):
    return subprocess.run(cmd,check=True,**kwargs)


def inspect(path):
    run(["qpdf","--check",str(path)])
    pages = subprocess.check_output(["pdftotext","-layout",str(path),"-"]).decode().rstrip().split("\f")
    assert len(pages)>200 and all(len(p.strip())>100 for p in pages)
    assert all("??" not in p for p in pages)
    data=json.loads(subprocess.check_output(["qpdf","--json","--json-key=qpdf",
                                             "--json-key=outlines","--json-key=pages",str(path)]))
    def bookmarks(rows):
        for row in rows:
            assert 1 <= row["destpageposfrom1"] <= len(pages)
            yield row["title"]
            yield from bookmarks(row["kids"])
    titles=list(bookmarks(data["outlines"]))
    obj=data["qpdf"][-1]
    page_ids={p["object"]:i for i,p in enumerate(data["pages"],1)}
    names=set()
    destinations={}
    for o in obj.values():
        v=o.get("value")
        if isinstance(v,dict) and isinstance(v.get("/Names"),list):
            names.update(v["/Names"][::2])
            for key,ref in zip(v["/Names"][::2],v["/Names"][1::2]):
                destinations[key]=page_ids[obj["obj:"+ref]["value"]["/D"][0]]
    # A valid name can silently point to an earlier equation or to the foot
    # of the previous page. Compare the actual page with the TeX record.
    offset=destinations["u:page.1"]-1
    toc=set()
    for line in path.with_suffix(".toc").read_text().splitlines():
        if line.startswith(r"\contentsline"):
            m=re.search(r"\{(\d+)\}\{([^}]+)\}%?$",line)
            assert m and m[2] not in toc, line
            assert destinations["u:"+m[2]]==offset+int(m[1]), line
            toc.add(m[2])
    labels=0
    for line in path.with_suffix(".aux").read_text().splitlines():
        m=re.match(r"^\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}\{.*\}\{([^}]+)\}\{[^}]*\}\}",line)
        if m:
            assert destinations["u:"+m[3]]==offset+int(m[2]),line
            labels+=1
    print(len(toc),"distinct contents entries and",labels,"labels agree with the printed pages")
    def links(x):
        if isinstance(x,dict):
            if x.get("/S")=="/GoTo" and isinstance(x.get("/D"),str):
                yield x["/D"]
            for c in x.values():
                yield from links(c)
        if isinstance(x,list):
            for c in x:
                yield from links(c)
    links_used=list(links(obj))
    assert len(links_used)>800 and not set(links_used)-names
    print(len(pages),"pages,",len(titles),"bookmarks,",len(links_used),"internal links, all resolved")


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def layout(path):
    """Locate the lowest visible ink of each letter page at 72 dpi.

    Ignore headers and folios. Use actual ink so that drawings and rules
    count even when text extraction would show a large empty region.
    """
    cutoff=bytes(int(pixel<224) for pixel in range(256))
    gaps=[]
    cmd=["pdftoppm","-r","72","-gray","-x","0","-y","62","-W","612","-H","668",str(path)]
    with subprocess.Popen(cmd,stdout=subprocess.PIPE) as proc:
        while header:=proc.stdout.readline():
            assert header==b"P5\n"
            width,height=map(int,proc.stdout.readline().split())
            assert (width,height)==(612,668) and proc.stdout.readline()==b"255\n"
            raster=proc.stdout.read(width*height)
            assert len(raster)==width*height
            last=raster.translate(cutoff).rfind(1)
            gaps.append(720-63-last//width)
        assert proc.wait()==0
    assert len(gaps)==int(subprocess.check_output(["qpdf","--show-npages",str(path)]))
    print("Excess above the bottom margin (points): mean %.1f, maximum %d" %
          (sum(gaps)/len(gaps),max(gaps)))
    for threshold in (36,72):
        print("Pages with at least",threshold,"extra points:",
              [i for i,g in enumerate(gaps,1) if g>=threshold])


def compile_pdf():
    work=TEMP/"pdfs"
    work.mkdir(parents=True, exist_ok=True)
    env=dict(os.environ, TMPDIR=str(TEMP), FORCE_SOURCE_DATE="1", SOURCE_DATE_EPOCH="1797984000", TZ="UTC")
    cmd=["latexmk","-norc","-pdf","-silent","-halt-on-error","-interaction=nonstopmode",
         "-file-line-error","-outdir=../tmp/pdfs","main.tex"]
    with (TEMP/"build.log").open("wb") as log:
        run(cmd,cwd=SOURCE,env=env,stdout=log,stderr=subprocess.STDOUT)
    log=(work/"main.log").read_text(errors="replace")
    bad=re.findall(r"^.*(?:Overfull|Missing character|undefined references|multiply defined|"
                   r"destination with the same identifier|LaTeX Warning:|Package hyperref Warning:|"
                   r"pdfTeX warning).*$",log,flags=re.M)
    if bad:
        sys.exit("\n".join(bad))
    aux=(work/"main.aux").read_text()
    for name,num in [("cu:fig:folds","5.3"),("fc:fig:walks","6.1"),("cor:numbers","8.1")]:
        assert "\\newlabel{"+name+"}{{"+num+"}" in aux,name
    inspect(work/"main.pdf")
    PDF.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(work/"main.pdf",PDF)
    print(sha(PDF),PDF.name)


def hexagon():
    """Include only used pdfLaTeX inputs. The ZIP root is the compilation directory."""
    fls = (TEMP/"pdfs/main.fls").read_text().splitlines()
    inputs = {line[6:].removeprefix("./") for line in fls if line.startswith("INPUT ")}
    files = sorted(f for f in SOURCE.rglob("*") if f.suffix in {".tex", ".pdf", ".png"})
    upload = OUT/"hp-folding-hexagon.zip"
    with ZipFile(upload, "w") as z:
        for path in files:
            key = path.relative_to(SOURCE).as_posix()
            assert key in inputs or str(path) in inputs, f"Unused source: {key}"
            assert not path.is_symlink()
            data = path.read_bytes()
            assert not any(x in data for x in [b"/Users/", b"Documents/", b"file://", b"ai-math-papers"])
            info = ZipInfo(key, (2026, 12, 25, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(upload) as z:
        assert not z.testzip() and "main.tex" in z.namelist()
        assert upload.stat().st_size <= 100*1024**2
        assert upload.stat().st_size + sum(f.file_size for f in z.infolist()) <= 250*1024**2
        print(upload.name, len(files), "inputs,", upload.stat().st_size, "bytes")


def sources():
    paths = [BASE/p for p in ["BUILD.md","build.py","checks.py","SUPPLEMENT.md"]]
    paths += [p for p in SOURCE.rglob("*") if p.suffix in {".tex",".pdf",".png"}]
    paths += list((OUT/"viewers").glob("*.json"))+list((OUT/"viewers").glob("*.html"))
    with ZipFile(OUT/"hp-folding-source.zip","w") as z:
        for p in sorted(paths):
            info=ZipInfo("hp-folding/"+p.relative_to(BASE).as_posix(),(2026,12,25,0,0,0))
            info.external_attr = 0o100644 << 16
            z.writestr(info,p.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
    files = [PDF]+sorted(OUT.glob("hp-folding-*.zip"))+sorted((OUT/"viewers").glob("*"))
    (OUT/"SHA256SUMS").write_text("".join(sha(p)+"  "+str(p.relative_to(OUT))+"\n" for p in files))


if __name__=="__main__":
    if not __debug__:
        sys.exit("Run without -O.")
    parser=argparse.ArgumentParser()
    parser.add_argument("--archive",action="store_true",help="Also package the TeX inputs and viewers.")
    parser.add_argument("--layout",action="store_true",help="Measure bottom space with pdftoppm.")
    args=parser.parse_args()
    run([sys.executable,"-B",str(BASE/"checks.py")],cwd=BASE)
    compile_pdf()
    if args.layout:
        layout(PDF)
    if args.archive:
        hexagon()
        sources()
