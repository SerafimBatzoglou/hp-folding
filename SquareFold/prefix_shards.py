"""Run or resume the circular prefix computation. One worker per invocation."""
import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import islice
from pathlib import Path
from subprocess import run
from random import Random
from time import sleep

from audit_prefix import walk


def rows(directory,shard,m,validate=True,rays=False):
    path = directory / f"{shard}.out"
    lines = path.read_text().splitlines()
    assert lines and lines[-1].startswith("result ")
    _,*summary = lines[-1].split()
    v = tuple(map(int,summary))
    count,target,total,passed,words,nodes,roots,seen,z,c,err = v
    assert count==m and target==(6*m+13)//8 and not err
    assert seen==2*(z+c)-roots and nodes>=words
    stats = {}
    for line in lines[:-1]:
        name,n,k,p,q = line.split()
        assert name=="depth" and int(n)==m
        depth = int(k)
        assert 16<=depth<2*m and depth%2==0 and depth not in stats
        assert int(p)>=int(q)>=0
        stats[depth] = int(p),int(q)
    assert sum(p for p,q in stats.values())==total
    assert sum(q for p,q in stats.values())==passed
    leaves = directory / f"{shard}.leaves"
    if validate:
        with leaves.open('rb') as data:
            cmd = [".scratch/replay138","rays"] if rays else [".scratch/replay109"]
            result = run(cmd,stdin=data,capture_output=True,check=True)
        counts = Counter()
        with leaves.open() as f:
            for line in f:
                kind,word = line.split()
                assert len(word)==2*m and kind in ({"C","Z","R"} if rays else {"C","Z"})
                counts[kind] += 1
        r=counts["R"]
        assert counts==Counter(Z=z-r,C=c,R=r)
        pre=f"{r} links, " if rays else ""
        assert result.stdout.decode().strip()==pre+f"rechecked {c} paths and {z-r} slides"
    return stats,v


def worker(m,shards,rays=False):
    directory = Path(f".scratch/ray{m}" if rays else f".scratch/p{m}")
    directory.mkdir(exist_ok=True,parents=True)
    for shard in shards:
        out = directory / f"{shard}.out"
        leaves = directory / f"{shard}.leaves"
        if not out.exists():
            a = out.with_suffix(".out.tmp")
            b = leaves.with_suffix(".leaves.tmp")
            with a.open("wb") as log, b.open("wb") as trace:
                run([".scratch/shard138" if rays else ".scratch/shard109",str(m),str(shard)],stdout=log,stderr=trace,check=True)
            b.replace(leaves)
            a.replace(out)
        _,v = rows(directory,shard,m,rays=rays)
        print("verified",m,shard,*v[2:],flush=True)


def chunk(lines,m,rays):
    """Each replay starts empty. No leaf depends on the preceding leaf."""
    cmd = [".scratch/replay138","rays"] if rays else [".scratch/replay109"]
    result = run(cmd,input=b"".join(lines),capture_output=True,check=True)
    counts = Counter()
    for line in lines:
        kind,word = line.decode("ascii").split()
        assert len(word)==2*m and kind in ({"C","Z","R"} if rays else {"C","Z"})
        counts[kind] += 1
    r,c,z = map(counts.__getitem__,"RCZ")
    pre=f"{r} links, " if rays else ""
    assert result.stdout.decode().strip()==pre+f"rechecked {c} paths and {z} slides"
    return counts


def finish(m,rays=False,jobs=1,manifest=None,wait=False):
    directory = Path(f".scratch/ray{m}" if rays else f".scratch/p{m}")
    records = [None]*64
    validated = {}
    report = ["shard probes covered words nodes roots refinements Z C R sha256"]
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        pending = deque()
        while len(validated)<64:
            ready = [i for i in range(64) if i not in validated and (directory / f"{i}.out").exists()]
            if wait and not ready:
                sleep(5)
                continue
            if not ready:
                raise FileNotFoundError("Missing shard results")
            i = ready[0]
            records[i] = rows(directory,i,m,validate=False,rays=rays)
            _,v = records[i]
            digest = sha256()
            counts = Counter()
            with (directory / f"{i}.leaves").open("rb") as stream:
                while lines := list(islice(stream,4096)):
                    for line in lines:
                        digest.update(line)
                    pending.append(workers.submit(chunk,lines,m,rays))
                    if len(pending)>=2*jobs:
                        counts.update(pending.popleft().result())
            while pending:
                counts.update(pending.popleft().result())
            r,c,z = map(counts.__getitem__,"RCZ")
            assert (z+r,c)==v[8:10]
            validated[i] = digest.hexdigest()
            if wait:
                print("audited",i,len(validated),flush=True)
    for i,(_,v) in enumerate(records):
        assert rows(directory,i,m,validate=False,rays=rays)==records[i]
    total = [sum(v[j] for _,v in records) for j in range(2,11)]
    print("result",m,(6*m+13)//8,*total,flush=True)
    rng = Random(110+m)
    samples = {"Z":[],"C":[]}
    if rays: samples["R"]=[]
    n = Counter()
    for i in range(64):
        digest = sha256()
        counts = Counter()
        with (directory / f"{i}.leaves").open("rb") as stream:
            for line in stream:
                digest.update(line)
                kind,word = line.decode("ascii").split()
                counts[kind] += 1
                n[kind] += 1
                a = samples[kind]
                if len(a)<32:
                    a.append(word)
                else:
                    k = rng.randrange(n[kind])
                    if k<len(a):
                        a[k] = word
        assert digest.hexdigest()==validated[i]
        r,c,z = map(counts.__getitem__,"RCZ")
        report.append(" ".join(map(str,(i,*records[i][1][2:8],z,c,r,validated[i]))))
    for group in samples.values():
        for word in group:
            walk(word,rng)
    assert (n["R"]+n["Z"],n["C"])==tuple(total[6:8])
    if manifest:
        Path(manifest).write_text("\n".join(report)+"\n")
    print("leaf methods",dict(n))
    print("physical walks",2*sum(map(len,samples.values())))


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("m",type=int,choices=range(17,31))
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--stop",type=int,default=64)
    parser.add_argument("--finish",action="store_true")
    parser.add_argument("--wait",action="store_true",help="audit each completed shard while others run")
    parser.add_argument("--jobs",type=int,default=1,help="parallel scalar replays for --finish")
    parser.add_argument("--manifest",help="write per-shard totals and leaf SHA256 after --finish")
    parser.add_argument("--rays",action="store_true",help="S138 split projections and repeated slides")
    parser.add_argument("--step",type=int,default=1,choices=range(1,65))
    options = parser.parse_args()
    assert 0<=options.start<options.stop<=64
    if options.finish:
        assert options.jobs>=1
        finish(options.m,rays=options.rays,jobs=options.jobs,manifest=options.manifest,wait=options.wait)
    else:
        assert options.jobs==1 and not options.manifest and not options.wait
        worker(options.m,range(options.start,options.stop,options.step),rays=options.rays)
