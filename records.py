"""Measure the pinned proof sources, check the timing ledger and package the Lean projects.
Run in a clone containing the four Git objects. No checkout or builds are needed.
Extracted supplements use --check, without Git or network access.
"""
import csv, hashlib, re, sys, subprocess, tarfile, zipfile, io
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O for all checks.')
BASE=Path(__file__).resolve().parent
PROJECTS=[
 ('Square','8163da4e5b65ce8ffab815ec5a0051ce660d4932','HPSquare','SquareHP','Validation/RESULTS.md'),
 ('Triangular','1ea731e8edccade898f07046d655a91fb4bb6a81','HPTriAPX','TriAPX','COMPARISON-RESULTS.txt'),
 ('Cubic','e4ea5a328c88efc0b630b76530c2d205c5da072e','HPAPX','CubicHP','Review/results/comparator.txt'),
 ('FCC','f91fc0aa9920fa8a7837b23f8fe7b31ff8687938','HPFCCAPX','FccHP','Comparator/evidence/full.log')]
def hours(n):
    s=n//1000
    return f'{s//3600}:{s//60%60:02}:{s%60:02}.{n%1000:03}'
def timing():
    rows=list(csv.DictReader((BASE/'timing.csv').open()))
    assert len(set((r['lattice'],r['started_unix']) for r in rows))==len(rows)
    good=[r for r in rows if r['status']=='completed']
    for who in [k[0] for k in PROJECTS]+['All']:
        g=[r for r in good if who in (r['lattice'],'All')]
        cols=[sum(int(r['duration_ms']) for r in g if r['phase']==k) for k in ('proof','Lean','review')]
        print(who,len(g),*[hours(n) for n in cols+[sum(cols)]],sum(cols))
    print('excluded',len(rows)-len(g),hours(sum(int(r['duration_ms']) for r in rows if r not in good)))
    t0=min(int(r['started_unix']) for r in rows)
    t1=max(int(r['finished_unix']) for r in rows)
    print('span',t0,t1,hours(1000*(t1-t0)))
def audit(who,prefix,files):
    import json
    def get(p):return files[prefix+p]
    def sha(p):return hashlib.sha256(get(p)).hexdigest()
    def library(key,index=False):
        names=sorted(n[len(prefix):] for n in files if n.startswith(prefix+key+'/') and n.endswith('.lean'))
        if index:names.insert(0,key+'.lean')
        return hashlib.sha256(''.join(f'{sha(k)}  {k}\n' for k in names).encode()).hexdigest()
    def matches(d):
        for k,v in d.items():assert sha(k)==v,(who,k)
    if who=='Square':
        rec=json.loads(get('Validation/evidence.json'))
        d=rec['sources'].copy()
        assert library('SquareHP',True)==d.pop('square_library')
        matches(d)
        assert len(rec['runs'])==8
        for k,v in rec['runs'].items():
            assert v['exit']==int(k not in ('judge','leche'))
        for k in ['judge','leche']:assert rec['runs'][k]['solution']==rec['exports']['solution']
        assert 'Your solution is okay!' in rec['runs']['judge']['output']
    if who=='Cubic':
        rec=json.loads(get('Review/results/receipt.json'))
        assert library('CubicHP')==rec['source_digest']
        matches(rec['input_sha256'])
        assert rec['comparator']['exit']==0 and len(rec['comparator']['kernels'])==4
        assert sha('Review/results/comparator.txt')==rec['comparator']['log_sha256']
        assert [a['exit'] for a in rec['controls'].values()]==[1]*4
    if who=='FCC':
        rec=json.loads(get('Comparator/evidence/receipt.json'))
        matches({'Comparator/'+p:v for p,v in rec['inputs'].items()})
        matches({'Comparator/evidence/'+p+'.log':v for p,v in rec['logs'].items()})
        assert sha('lake-manifest.json')==rec['manifest']
        assert rec['exit_codes']==dict(full=0,mismatch=1,placeholder=1)
        if '--check' not in sys.argv:
            tree=subprocess.check_output(['git','rev-parse',PROJECTS[-1][1]+':'+prefix+'FccHP'],cwd=BASE.parent,text=True)
            assert tree.strip()==rec['library_tree']
    if who=='Triangular':
        txt=get('COMPARISON-RESULTS.txt').decode()
        for name in ['lake-manifest.json','expander-proof.patch','HPStatement.lean','HPChallenge.lean','HPSolution.lean','comparator.json']:
            assert sha(name)+'  '+name in txt
        for k in ['Lean default','Lean paranoid','lean4lean','nanoda','con-leche','con-ron']:
            assert k+' kernel accepts the solution' in txt
        assert 'COMPARATOR STATUS 0' in txt and txt.count('error: Const does not match')==4
        assert "error: Illegal axiom detected: 'sorryAx'" in txt


def data():
    files={}
    for who,rev,root,lib,evidence in PROJECTS:
        prefix=root+'/Lean/'
        if '--check' in sys.argv:
            for p in (BASE/prefix).rglob('*'):
                if p.is_file() and '.lake' not in p.parts:
                    files[p.relative_to(BASE).as_posix()]=p.read_bytes()
        else:
            raw=subprocess.check_output(['git','archive',rev,prefix],cwd=BASE.parent)
            with tarfile.open(fileobj=io.BytesIO(raw)) as t:
                for f in t:
                    if f.isfile():files[f.name]=t.extractfile(f).read()
        assert files[prefix+'lean-toolchain'].strip()==b'leanprover/lean4:v4.36.0'
        assert b'con-ron' in files[prefix+evidence].lower()
        audit(who,prefix,files)
        code=[v for k,v in files.items() if k.startswith(prefix+lib+'/') and k.endswith('.lean')]
        assert code
        counts=[len(code),sum(len(v.splitlines()) for v in code),
                sum(len(re.findall(rb'^(?:@.* )?(?:private |protected )?theorem ',v,re.M)) for v in code)]
        print(who,*counts)
        yield counts,files
def portable(files):
    # Include the two distinct companion libraries needed by the planar projects.
    import json, tempfile
    tri="companions/triangular/Lean/"
    aux="HPAPX/Lean/"
    sqrev='5140fbdf392b762d4fcb748cb49126cfa2de904e'
    trev='42f60441904eb694d8ff1333297d51cdd4f435d7'
    part='CubicHP/StackExpanderPort.lean'
    if '--check' in sys.argv:
        for p in (BASE/tri).rglob('*'):
            if p.is_file() and '.lake' not in p.parts:files[p.relative_to(BASE).as_posix()]=p.read_bytes()
    else:
        def tree(rev,suffix):
            return subprocess.check_output(['git','rev-parse',rev+':'+aux+suffix],cwd=BASE.parent)
        for k in ['CubicHP','CubicHP.lean','lakefile.toml','lean-toolchain','lake-manifest.json']:
            assert tree(sqrev,k)==tree(PROJECTS[2][1],k),k
        raw=subprocess.check_output(['git','archive',trev,aux],cwd=BASE.parent)
        with tarfile.open(fileobj=io.BytesIO(raw)) as t:
            for f in t:
                if f.isfile() and (f.name.endswith('.lean') or Path(f.name).name in ('lakefile.toml','lean-toolchain','lake-manifest.json')):
                    files[tri+f.name[len(aux):]]=t.extractfile(f).read()
        (BASE/'tmp').mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=BASE/'tmp') as wd:
            p=Path(wd)/aux/part
            p.parent.mkdir(parents=True)
            p.write_bytes(files[tri+part])
            subprocess.run(['git','apply','--no-index','--unidiff-zero','-'],cwd=wd,check=True,
                           input=files['HPTriAPX/Lean/expander-proof.patch'])
            files[tri+part]=p.read_bytes()
    assert hashlib.sha256(files[tri+part]).hexdigest()=='66376ba9805f388ed7a61771bff456d290e1f38fbd16a99d40fae706d3a508a1'
    for root,other,rev in [('HPSquare',aux,sqrev),('HPTriAPX',tri,trev)]:
        m=json.loads(files[root+'/Lean/lake-manifest.json'])
        assert [p['rev'] for p in m['packages'] if p['name']=='cubic_hp']==[rev]
        entry=dict(name='cubic_hp',type='path',dir='../../'+other.rstrip('/'),inherited=False)
        k=root+'/Lean/local-cubic.json'
        config=dict(version=m['version'],packages=[entry])
        if '--check' in sys.argv:assert json.loads(files[k])==config
        else:files[k]=(json.dumps(config,indent=2)+'\n').encode()


def main():
    timing()
    sums=[0,0,0]
    for counts,files in data():
        sums=[a+b for a,b in zip(sums,counts)]
    portable(files)
    print('Total modules, lines, theorem lines',*sums)
    for p in ['timing.csv','records.py','REPLAY.md','checks.py','gaps.py','gap_replay.py','GapBounds.lean']:
        files[p]=(BASE/p).read_bytes()
    if '--check' in sys.argv:
        files['draw.py']=(BASE/'draw.py').read_bytes()
        for row in (BASE/'SHA256SUMS').read_text().splitlines():
            digest,name=row.split('  ',1)
            assert hashlib.sha256(files[name]).hexdigest()==digest,name
        print('All listed files match.')
        return
    files['draw.py']=(BASE/'source/draw.py').read_bytes()
    files['SHA256SUMS']=''.join(hashlib.sha256(files[k]).hexdigest()+'  '+k+'\n' for k in sorted(files)).encode()
    with zipfile.ZipFile(BASE/'output/hp-four-lean.zip','w') as z:
        for k,v in sorted(files.items()):
            i=zipfile.ZipInfo(k,(2026,12,18,0,0,0))
            i.external_attr=(0o100755 if v.startswith(b'#!') else 0o100644)<<16
            z.writestr(i,v,compress_type=zipfile.ZIP_DEFLATED)
if __name__=='__main__':
    main()
