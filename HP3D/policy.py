"""Synthesize and run the finite lookahead HP folding algorithms in GAME.md."""
from array import array
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
from fold import wide, score, fold

ROOT = Path(__file__).resolve().parent
EXE = ROOT/'.scratch/game'
# actions, lookahead, asymptotic rate in 1/10000, second slope in 1/1000, pure rate
STAGES = (
    (4,6,6260,3020,6218),
    (4,7,6280,3040,6238),
    (4,8,6295,3040,6253),
    (8,7,6320,3060,6278),
    (8,8,6350,3060,6308),
    (8,11,6380,3100,6338),
    (8,12,6420,3120,6378),
    (8,13,6435,3120,6393),
    (8,14,6460,3140,6418),
    (8,15,6480,3150,6438),
)
FLIP = (0,2,1,3,5,4,7,6)
WORDS = (('XYZ',), ('XAYZ',), ('XYCZ',),
         ('XYACZ','XAYCZ','XACYZ'), ('XLAYZ',), ('XYCRZ',),
         ('XLAYCZ','XLACYZ'), ('XAYCRZ','XYACRZ'))


def permits(word, x):
    # Edges at X-L or R-Z must be covalent. Y can have no positive
    # incident gap if both A and C are used, at most one if just one is used.
    if ('L' in word and x & 1) or ('R' in word and x >> (len(word)-2) & 1):
        return False
    y = word.index('Y')
    return ((x >> (y-1)) & 3).bit_count() <= 2-int('A' in word)-int('C' in word)


def jobs(stage):
    t,w,r,q,_ = stage
    return [(t,w,10*r,-r,20000),(t,w,q,0,1000)]


def build():
    EXE.parent.mkdir(exist_ok=True)
    run(['clang++','-std=c++17','-O3','-Wall','-Wextra',str(ROOT/'game.cpp'),
         '-o',str(EXE)],check=True)


def synthesize(job, replay=False):
    t,w,a,b,c = job
    with TemporaryDirectory(dir=EXE.parent) as d:
        file = Path(d)/'cert'
        args = [str(EXE),*map(str,job),'150',str(file)]
        res = run(args,check=True,capture_output=True,text=True)
        record = tuple(map(int,res.stdout.split()))
        if record[:5] != job or record[6] or 2*record[7] < -(19 if w==16 else 18)*c:
            raise ValueError(record)
        if replay:
            run([str(EXE.with_name("replay")),*map(str,job),str(file)],check=True)
        data = array('i')
        assert data.itemsize == 4
        with file.open('rb') as f:
            data.fromfile(f,4*t*t*(1<<w))
            assert not f.read(1)
        return record,data


def decision(data,t,w):
    state = 0
    finish = False
    def select(gs, start, side):
        nonlocal state,finish
        if side%2==0 and len(gs)-16-start <= 12:
            finish=True
        if finish:
            return 'XYZ'
        window = sum(1<<i for i,n in enumerate(gs[start:start+w]) if n)
        act = data[(state<<w)+window] & 15
        word = next(v for v in WORDS[act] if permits(v,window))
        ph = side % 4
        m = FLIP[act] if ph%2 else act
        bottom,top = state%t,state//t%t
        if ph in (1,2):
            top = m
        else:
            bottom = m
        state = (ph+1)%4*t*t+top*t+bottom
        return word
    return select


def improve(s, best, job, data):
    for direction in (1,-1):
        w = wide(s[::direction], decision(data,*job[:2]))[::direction]
        if score(s,w)>score(s,best):
            best = w
    return best


def solve(s, stage=11, cumulative=True):
    """Stage 1 is the greedy rule. Stages 2..11 try two more finite policies."""
    if not 1<=stage<=1+len(STAGES):
        raise ValueError('Invalid stage')
    best = fold(s)
    if stage > 1:
        build()
        for rule in (STAGES[:stage-1] if cumulative else [STAGES[stage-2]]):
            for job in jobs(rule):
                record,data = synthesize(job)
                best = improve(s,best,job,data)
                del data
    return best


if __name__ == '__main__':
    s = sys.argv[1]
    w = solve(s,int(sys.argv[2]) if len(sys.argv)>2 else 11)
    print(score(s,w),w)
