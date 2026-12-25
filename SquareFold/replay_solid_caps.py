"""Independent integer replay of S125 after S144. Start with short counts and endpoint demands."""


def half_cost(e, c, t):
    # Two readings together. Either every marked gap is unhooked and
    # singly marked, or at least one gap is saved in the cap count.
    if not e:
        return 0
    raw = e*(2*(c-t)+3*t)
    border = 3 if e==1 else 6*e
    # One mark can miss a given HPH once. Two or more can miss
    # it twice. In the latter case two cap credits are saved
    # unless the double-marked gap encloses only two sites.
    loss = 2 if e==1 else 4
    return max(0,min(raw-border, raw-border-loss*(c-t)+2*loss))


def replay():
    tests = detail = 0
    worst = (10**9,)
    for m in range(26,208):
        for n in range(m,m+8):
            h = n+m
            ordinary = (6*m+7)//8
            largest = (6*m+7+3*(1+(n!=m)))//8
            modes = [(ordinary,0)] if n==m else [((6*m+10)//8,0)]
            if n!=m and largest>modes[0][0]:
                modes.append((largest,1))
            for target,seam in modes:
                # Loop on B first. Exactly the permitted A's follow by division.
                for b0 in range((m+1)//2,m+1-seam):
                    B = b0+seam
                    for A in range(max(n//2+1,(n*b0+3*b0-m-1)//(3*b0-m)),n+1):
                        w = h-A-B
                        constant = (3*n*m+A*(3*B-m)-n*B+2*h*(2-target))
                        tests += 1
                        if constant-3*w > 800:
                            continue  # Even b=11 costs under 800.
                        for blocks in range(1,12):
                            # Independent screening with exact short counts.
                            c = constant-3*w-2*blocks
                            e0 = max(0,2*blocks*(min(A,B)-3)-2*(A+B))
                            H0 = -12-6*blocks
                            if 2*(c+H0+e0-6*(7*blocks+11)) > blocks**2:
                                continue
                            for triples in range(max(0,2-blocks),min(A+B,2*m-blocks)+1):
                                u = triples+blocks
                                value = 2*(c-6*u)
                                if 2*m>triples+3*blocks:
                                    value += 2*(w-9)
                                    if triples:
                                        value += 8 if A+3<=n and B+3<=m else 4
                                else:
                                    value += 2*H0
                                if triples>6*blocks+8:
                                    deficit=triples%2 if blocks<3 else blocks**2
                                    value += max(0,(triples-6*blocks-8)**2-deficit)
                                if value+2*e0>0:
                                    continue
                                # Enumerate the number of marked X ends. Recover a,v.
                                for ex in range(u%2,2*blocks+1,2):
                                    ey = 2*blocks-ex
                                    a = (u-ex)//2
                                    v = (u-ey)//2
                                    if a<0 or v<0 or a>A or v>B:
                                        continue
                                    pay = half_cost(ex,B,v)+half_cost(ey,A,a)
                                    extra = max(0,n+a-2*A)+max(0,m+v-2*B)
                                    result = value+pay+2*extra
                                    assert result>0
                                    worst = min(worst,(result,m,n,A,B,blocks,u,a))
                                    detail += 1
    print(tests,"short profiles,",detail,"refined profiles. Minimum",worst)


if __name__=="__main__":
    replay()
