"""Prepare the pure cubic and one quadratic per auxiliary mask for the paired bands."""
from fractions import Fraction as Q
from math import lcm, prod
import re
from compact_slot import Linear, basis, numbers, integral
from compact_paired_supports import DIR, supports, signed
import paired_cubic as p

EXTRA = (5, 6, 7, 8, 23, 300, 301)


def model(band):
    units = basis(18)
    prices = list(map(Linear, zip(*(p.forms(u,band) for u in units))))
    h, x, g, r, v, *fs = map(Linear, zip(*(p.feature(u) for u in units)))
    left, right = fs[:6], fs[6:]
    mu, B, t = g+v, h-g-v, g+v-r
    alpha, beta, K, _ = p.constants(p.CUT,band)
    A = 3*(29380*h-2926*g-4338*r-4464*(x+v))/(4*5876)+h/100000
    tan = Q(19,50)*t-Q(361,5000)*h
    pure = [(1,Q(7,2)*h+g-A,h,h),(-7,x,mu,h)]
    mixed = {}
    main = {0:h,1:x,2:g,3:r,4:v}
    items = (DIR/"CompactPairedRows.lean").read_text().split("def runs")[0]
    rows = re.findall(r"⟨(\d+),(\d+),(\d+),(false|true),\.(\w+)⟩",items)
    assert len(rows) == 58
    for i,o,base,mirror,a,b in ((0,286,4,11,left,right),(286,0,11,4,right,left)):
        n,u,j,I,d,S = a
        m,w,k,J,e,T = b
        main.update({i+27:S+t,i+29:n,i+61:u,i+52:j,i+42:I,i+71:d})
        P = j+d+units[base+5]
        R = k+e+units[mirror+5]
        s, ell = n-I, P-j
        H0 = (K-Q(1,2))*s+Q(5,4)*(I-u)
        pure.extend([
            (Q(9,4),P,t+T,h),(-1,mu,P+u,h),
            (Q(1,2),t,n+s,m),(Q(1,2),t,s,m-J),(Q(1,2),t,I,J),
            (1,B-r+S,m,K*n+u),(1,tan,n,n),(Q(1,2),tan,n,m),
            (1,w,h-x,units[2]),(-1,w,mu,n-u),(Q(1,2),m,mu,ell),
            (Q(1,4),ell,k,g-n),(-Q(8,625),ell,ell,h),(1,J,H0,g-n)])
        def add(l,c,a,b):
            mixed.setdefault(l,[]).append((c,a,b))
        add(o+64,Q(9,4),P,B)
        add(o+31,1,h,Q(9,4)*n+Q(5,4)*s)
        add(o+31,Q(1,2),m,j)
        add(i+31,-Q(1,4),ell,k)
        add(i+31,-1,J,H0)
        for l in (39,40):
            add(o+l,1,B,K*n+u)
        add(o+62,1,ell,h)
        add(o+63,1,ell,B)
        add(i+56,Q(1,4),ell,R-k)
        add(o+57,Q(2,25),ell,ell)
        for l,y,z in [(65,j-d,h),(75,j-d,mu),(76,j-d,v+n),(80,d,h),(77,d,h),
                      (78,d,mu),(79,d,v+n),(82,d,v+n),(83,ell-d,h),(85,ell-d,v+n)]:
            add(o+l,Q(5,4),y,z)
        add(i+36,Q(5,4),B-r+S,k)
        slots = {124:R-k,125:k,126:w+k-J,127:J-k,128:J-w,129:m-J,178:J-k,179:w+k-J,51:R-k}
        for wt,lab,mask,top,tag in rows:
            θ = Q(53 if top=="true" else 43,100)
            D = h-g-(1 if top=="true" else 2)*r
            slope = θ*(2*D-(v-S))-θ**2*h-(v-S)/40
            scale = Q(int(wt),8)*dict(single=1,mass=alpha,blank=beta)[tag]
            other = slots[int(mask)]
            if int(lab)==67:
                pure.append((scale,other,slope,n-u))
            else:
                add(i+int(lab),scale,other,slope)
    return prices,pure,mixed,main


def data(band,scale0,cols):
    return prepare(band,scale0,cols,model(band),p.read()[band],(),p.CUT,Q(1,10))


def prepare(band,scale0,cols,polys,table,more,cut,cap,tests_at=p.conditions):
    prices,pure,mixed,main = polys
    n,pairs,swap,_ = p.layout(more)
    rows,lines,squares = table
    first = len(prices)-n-1
    def mirror(v):
        return Linear(v[i] for i in swap)
    prices.append(-1*prices[-1])
    use = list(prices[first:-2])
    assert use == basis(n)
    ded = []
    for k,j,c in lines:
        if isinstance(k,tuple):
            assert c >= 0
            i,l = k
            ded.append((c/2,i,l,j))
            ded.append((c/2,*(prices.index(mirror(prices[h])) for h in (i,l,j))))
            continue
        i,l = pairs[k]
        assert j==first+n or c>=0
        index = first+n+1 if c<0 else j
        for a,b,v in ((i,l,prices[index]),(swap[i],swap[l],mirror(prices[index]))):
            ded.append((abs(c)/2,first+a,first+b,prices.index(v)))
    sq = []
    for j,c,vec in squares:
        assert c>=0
        sq.extend([(c/2,j,vec),(c/2,prices.index(mirror(prices[j])),mirror(vec))])
    aux = dict(zip(EXTRA,basis(7),strict=True))
    zero = [Q(0)]*(n+7)
    frame = {i:Linear(list(main.get(i,zero[:n]))+list(aux.get(i,zero[n:])))
             for i in sorted(main.keys()|aux.keys())}
    front = [8]+sorted(frame.keys()-{8})
    back = sorted(cols.keys()-frame.keys())
    assert len(front)==n+6 and sorted(mixed)==back and set(front)<=cols.keys()
    grants = {}
    for i,(_,ls) in enumerate(rows):
        for j,c in ls:
            grants.setdefault(1001+j,[0]*len(pairs))[i] += integral(c*scale0)
    cond = {i:tests_at([Q(i == j) for j in range(780)],band,cut,cap) for i in p.COMMON}
    for l in grants:
        frame[l] = sum((-cond[i][l-1001]*frame[i] for i in cond), Linear(zero))
    denom = lcm(*(t.denominator for v in frame.values() for t in v))
    terms = pure+[t for l in back for t in mixed[l]]
    bank = list(dict.fromkeys(prices+[x for t in terms for x in t[1:]]))
    d = {x:lcm(*(t.denominator for t in x)) for x in bank}
    def weight(t):
        return Q(t[0])/prod(d[x] for x in t[1:])
    def divisor(i,l,j):
        return d[prices[i]]*d[prices[l]]*d[prices[j]]
    scale = lcm(scale0*denom,*(weight(t).denominator for t in terms),
                *((c/divisor(i,l,j)).denominator for c,i,l,j in ded),
                *((c/d[prices[j]]).denominator for c,j,_ in sq))
    fee = scale//(scale0*denom)
    module,graph,script,description = "Cubic","Paired","compact_paired","PAIRED_CUBIC"
    return locals()

def test_text(a,label,dep,body):
    return f"""module

public import HP3D.Compact{dep}

/-! {a['description']} band {label}. Generated by Lean/tools/{a['script']}.py. -/
@[expose] public section
namespace HP3D.Profile.Compact.{a['module']}{label}
open HP3D.Wide.Tensor

set_option maxRecDepth 24000
set_option maxHeartbeats 95000000

{body.strip()}

end HP3D.Profile.Compact.{a['module']}{label}
"""


def render(label,dep,a):
    n,first = a["n"],a["first"]
    d,bank,denom,scale,prices = [a[k] for k in ("d","bank","denom","scale","prices")]
    def ref(x):
        return f"f{bank.index(x)}"
    def term(t):
        args = ",".join(ref(x) for x in t[1:])
        if len(t)==3:
            args += ",fun _ => 1"
        return f"(({args}),{integral(a['weight'](t)*scale)})"
    def define(name,ty,items):
        return f"def {name} : List {ty} := [\n  "+",\n  ".join(items)+"]\n"
    def mapping(tag,sl):
        return f"def {tag} : ℕ → Form\n"+"\n".join(
            f"  | {i} => Merge.readVector {numbers(denom*t for t in val[sl])}"
            for i,val in a["frame"].items())+"\n  | _ => fun _ => 0\n"
    out = [f"""def denom : ℕ := {denom}
def scale : ℕ := {scale}
def fee : ℕ := {a['fee']}

def main (l : ℕ) := {numbers(a['front'])}.contains l
def front := {a['graph']}{label}.costs.filter (fun r => main r.1)
def back := {a['graph']}{label}.costs.filter (fun r => !(main r.1))
"""]
    out.append("\n".join(f"def f{i} : Form := Merge.readVector {numbers(d[x]*x)}" for i,x in enumerate(bank))+"\n")
    out.append("def prices : ℕ → Form\n"+"\n".join(
        f"  | {i} => {ref(x)}" for i,x in enumerate(prices))+"\n  | _ => f0\n")
    out.append(define("purePart","(Triple × ℤ)",map(term,a["pure"])))
    out.append("def rule : ℕ → Table\n"+"\n".join(
        f"  | {l} => ["+",".join(map(term,a["mixed"][l]))+"]" for l in a["back"])+"\n  | _ => []\n")
    out.extend([mapping("left",slice(0,n)),mapping("right",slice(n,None))])
    out.append("def grants : Vector.Matrix := [\n  "+",\n  ".join(
        f"({i},{signed(c)})" for i,c in a["grants"].items())+"]\n")
    out.append(define("uses","Use",(f"({k},{first+i},{first+j})" for k,(i,j) in enumerate(a["pairs"]))))
    out.append(define("deductions","Deduction",(f"({integral(scale*c/a['divisor'](a1,b,j))},{a1},{b},{j})"
                                                for c,a1,b,j in a["ded"])))
    out.append(define("squares","Square",(f"({integral(scale*c/d[prices[j]])},{j},Merge.readVector {numbers(v)})"
                                         for c,j,v in a["sq"])))
    out.append("""def mainFees := fees fee prices (Vector.rent left front grants) uses
def auxFees := fees fee prices (Vector.rent right front grants) uses""")
    return test_text(a,label,dep,"\n".join(out))




def batches(a):
    """Emit candidate partial sums. Batch verifies each integer and its magnitude."""
    K = a.get("bits",140)
    from itertools import permutations
    from functools import cache
    n,first = a["n"],a["first"]
    def form(v):
        return tuple(integral(x) for x in a['d'][v]*v)
    def scaled(c,j):
        return integral(a['scale']*c/a["d"][a['prices'][j]])
    terms = [(integral(a['scale']*a['weight'](t)),*(form(x) for x in t[1:])) for t in a["pure"]]
    ps = list(map(form,a["prices"]))
    matrix = {l:a["cols"][l] for l in a['front']} | a["grants"]
    frame = {l: [integral(x*a['denom']) for x in a['frame'][l][:n]] for l in matrix}
    for i,(j,k) in enumerate(a["pairs"]):
        z = tuple(sum(col[i]*frame[l][m] for l,col in matrix.items()) for m in range(n))
        terms.append((-a['fee'],ps[first+j],ps[first+k],z))
    for c,j,v in a['sq']:
        terms.append((-scaled(c,j),tuple(v),tuple(v),ps[j]))
    for c,i,k,j in a['ded']:
        terms.append((-integral(a['scale']*c/a['divisor'](i,k,j)),ps[i],ps[k],ps[j]))

    @cache
    def code(t,s):
        return sum(v << ((K+1)*s*i) for i,v in enumerate(t))

    def block(items):
        mag = val = 0
        for c,*vs in items:
            mag += 6*abs(c)*prod(max(map(abs,v)) for v in vs)
            val += c*sum(code(u,1)*code(v,n)*code(w,n*n) for u,v,w in permutations(vs))
        assert mag < (1<<K)
        chunks = [hex((abs(val)>>j) & (2**8192-1)) for j in range(0, abs(val).bit_length(),8192)]
        digits = ",\n   ".join(chunks)
        sign = "-" if val<0 else ""
        return f"⟨{sign}((chunks [\n   {digits}]:ℕ):ℤ),{mag}⟩"
    step = 90 if n==18 else 72
    return [(len(terms[i:i+step]),block(terms[i:i+step])) for i in range(0,len(terms),step)]


def batch_files(label,a):
    name = a["module"]+label
    K = a.get("bits",140)
    bs = batches(a)
    prev = name+"Aux"
    goal = "atoms (purePart ++ mainFees) prices deductions squares"
    for i,(count,block) in enumerate(bs):
        text = f"def atoms0 := {goal}\n" if not i else f"def atoms{i} := atoms{i-1}.drop {bs[i-1][0]}\n"
        piece = f"(atoms{i}.take {count})" if i+1 < len(bs) else f"atoms{i}"
        text += f"""
def b{i} : HP3D.Wide.Block := {block}

theorem block{i} : batch {K} {a['n']} {piece} b{i} := by decide +kernel
"""
        tag = name+f"Block{i}"
        mod = test_text(a,label,prev,text)
        if not i:
            mod = mod.replace("/-!","public import HP3D.WidePortions\n\n/-!")
        (DIR / f"Compact{tag}.lean").write_text(mod)
        prev = tag
    expr = f"block{len(bs)-1}"
    for i in reversed(range(len(bs)-1)):
        expr = f"(together (p:=atoms{i}) block{i} {expr})"
    mod = test_text(a,label,prev,f"""
theorem checkedMain : squared {K} {a['n']} (purePart ++ mainFees) prices deductions squares :=
  HP3D.Wide.Tensor.conclude {expr} (by decide +kernel)
""")
    (DIR / f"Compact{name}Main.lean").write_text(mod)


def make(label,dep,a):
    name = a["module"]+label
    def save(tag,source):
        (DIR / f"Compact{name}{tag}.lean").write_text(source)
    save("",render(label,dep,a))
    count = len(a["pairs"])
    save("Aux",test_text(a,label,name,f"""
theorem integrity : Vector.positive {count} grants ∧ inRange {count} uses := by decide +kernel

theorem checkedAux : Mixed.certify 151 {a['n']} 7 auxFees := by decide +kernel
"""))
    batch_files(label,a)
    prev = a["module"]+a.get("end","DMain" if a["graph"]=="Four" else "CMain") if label=="A" else a["module"]+chr(ord(label)-1)+"Rest"
    if a.get('serial'):
        prev = name+"Main"
    test = f"Vector.each 151 {a['n']} (fee*denom) prices uses rule"
    for i in range(3):
        key = f"tail{i}"
        source = "back" if not i else f"tail{i-1}.drop 42"
        piece = key if i==2 else f"({key}.take 42)"
        mod = test_text(a,label,prev,f"""
def {key} := {source}
theorem group{i} : {test} {piece} := Vector.quick_sound (by decide +kernel)
""")
        if not i and label=="A":
            mod = mod.replace("/-!","public import HP3D.CompactVectorQuick\n\n/-!")
        save(f"Group{i}",mod)
        prev = name+f"Group{i}"
    expr = "group2"
    for i in reversed(range(2)):
        expr = f"(Vector.each_split (d:=tail{i}) group{i} {expr})"
    mod = test_text(a,label,prev,f"""
theorem checkedRest : {test} back :=
  {expr}
""")
    save("Rest",mod)


if __name__ == "__main__":
    scale0,cs = supports()
    dep = "VectorTransfer"
    for label,band,cols in zip("ABC",p.read(),cs,strict=True):
        a = data(band,scale0,cols)
        print(label,a["denom"],a["scale"],a["fee"])
        make(label,dep,a)
        dep = f"Cubic{label}Main"
