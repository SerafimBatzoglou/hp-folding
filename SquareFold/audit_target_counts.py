"""S103. Verify the choice of sample and independently recount drawn contacts."""
from random import Random
from check_universal import verify_walk
from matched_edges import candidate
from target_counts import EXTRA, LARGE, JOINT, request, threshold


def word(m, n, e, mode, rng):
    # The even positions are the smaller parity. Both ends are even.
    l = max(n,m+1) + (0,m,3*m)[mode]
    ends = [0,2*l][:e]
    if mode:
        X = rng.sample(range(2,2*l,2), m-e)
        Y = rng.sample(range(1,2*l,2), n)
    else:
        X = range(2,2+2*(m-e),2)
        Y = range(1,2*n,2)
    sites = {*X,*Y,*ends}
    w = "".join("H" if i in sites else "P" for i in range(2*l+1))
    if rng.randrange(2):
        w = w[::-1]
    if rng.randrange(2):
        w = "PP"+w
        # Keep any designated ends free of new P residues.
        if w[2]=="H":
            w = w[2:]
    assert w[::2].count("H")==m and w[1::2].count("H")==n
    assert int(w[0]=="H")+int(w[-1]=="H")==e
    return w


def main():
    rng = Random(103)
    samples = walks = contacts = 0
    for m in (*range(24,256),256,257,258,259,511,512,1023,1024,4095,4096,5007):
        for e in range(3):
            t = (3*(2*m+e)+7)//8
            n = threshold(m,t)
            if m>=256:
                assert n==min((m*r+999)//1000+offsets[4*t-3*m]
                              for a,r,offsets in LARGE+JOINT if a<=m)
            for delta in (-1,0,1):
                w = word(m,n+delta,e,(m+e+delta)%3,rng)
                choice = request(w)
                samples += 1
                if delta<0:
                    assert choice is None or choice[1]<t
                    if m>35 or choice is None:
                        continue
                else:
                    assert choice==(n,t)
                    if not (m<=35 or (e==2 and not delta and m in (49,90,159,255,256,257))):
                        continue
                val = verify_walk(w,candidate(w,request=choice))
                assert val>=choice[1]
                walks += 1
                contacts += val
    print("boundary tests, drawings, contacts",samples,walks,contacts,flush=True)
    for m,n,t in EXTRA:
        for mode in range(3):
            for extra in (0,2):
                w = word(m,n+extra,2,mode,rng)
                assert request(w)==(n,t)
                val = verify_walk(w,candidate(w,request=request(w)))
                assert val>=t
                walks += 1
                contacts += val
    print("including extra cases",walks,contacts)


def check_larger():
    # m=2 mod 4 with two minority ends gives d=6. Reversing the
    # word exercises the other reading with the same selected counts.
    rng = Random(104)
    for m,mode in ((258,0),(514,1),(1026,0)):
        t = (3*m+6)//4
        n = threshold(m,t)
        w = word(m,n,2,mode,rng)[::-1]
        assert request(w)==(n,t)
        value = verify_walk(w,candidate(w,request=request(w)))
        assert value>=t
        print("larger boundary",m,n,t,value,flush=True)


if __name__=="__main__":
    main()
    check_larger()
