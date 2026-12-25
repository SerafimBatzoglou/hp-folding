"""Turn the depth-first comparison log into one-step prefix obligations."""
from wiring import ROOT
from layers import OUT, header, intervals
P=ROOT/'bound'

def read_links(n):
    with open(P/f'layer{n}.txt') as f:
        count=int(next(f))
        tags=[]
        links=[]
        for j in range(count):
            p,d,*a=map(int,next(f).split())
            tags.append(p)
            links.append(list(zip(a[::2],a[1::2])))
        return tags,links

def programs():
    classes=[read_links(n) for n in range(72)]
    pending=[[[] for _ in par] for _,par in classes]
    top=[[] for _ in classes]
    acts=[[[[] for k in range(3)] for _ in par] for _,par in classes]
    refs=list(map(int,(P/'index.txt').read_text().split()))
    with open(P/'program.txt') as f:
        stream=map(int,f)
        def visit(n,x,u,c):
            t=next(stream)
            if t>=0:
                return refs[t]<<2
            if t< -1:
                assert n==0
                return (-t-2)<<2|1
            assert n>0 and u<1<<68 and c<256
            i=len(pending[n][x])
            pending[n][x].append(u<<8|c)
            for k,y in classes[n][1][x]:
                assert len(acts[n-1][y][k])==i
                fee=4-(k==2)-(k==0 and classes[n-1][0][y])-(n==1 and k!=0)
                acts[n-1][y][k].append(visit(n-1,y,u*4+k,c+fee))
            return i<<2|2
        for n in range(1,72):
            for x,tag in enumerate(classes[n][0]):
                top[n].append(visit(n,x,1,7-tag))
        assert next(stream,None) is None
    return classes,pending,top,acts

from prefixes import packed

def array(f,name,values,width):
    if values:
        assert max(values)<1<<width
        packed(f,values,name,width,step=384)
    else:
        print(f"noncomputable def {name} : Pack.Row := fun _ => 0",file=f)

def tasks(n,lists):
    with (OUT/f'Tasks{n}.lean').open('w') as f:
        header(f,["Roots"])
        heads=[]
        data=[]
        for items in lists:
            heads.append(len(data)|(len(items)<<16))
            data+=items
        assert len(data)<65536
        array(f,'ptr'+str(n),heads,32)
        array(f,'todo'+str(n),data,76)
        print(f"noncomputable def tasks{n} : Tasks := ⟨ptr{n},todo{n}⟩",file=f)
        print('end Ratio.Band',file=f)

def rule(n,answers):
    start=[]
    flat=[]
    lengths=[]
    for lst in answers:
        for ans in lst:
            start.append(len(flat))
            flat+=ans
            lengths.append(len(ans))
    with (OUT/f'Rule{n}.lean').open('w') as f:
        deps=["Generated.Paths",f"Generated.Tasks{n}",f"Generated.Data{n}"]
        if n>1:deps.append(f'Generated.Tasks{n-1}')
        header(f,deps)
        array(f,'index'+str(n),start,20)
        array(f,'reply'+str(n),flat,21)
        old='Tasks.empty' if n==1 else f'tasks{n-1}'
        print(f"""
noncomputable def rule{n} : Rules :=
  ⟨layer{n},{old},tasks{n},⟨paths,506587⟩,index{n},reply{n}⟩

end Ratio.Band""",file=f)
    return lengths

def grouping(lengths,limit):
    lo=0
    size=0
    for i,v in enumerate(lengths):
        if size+1+v>limit and i>lo:
            yield lo,i
            lo=i
            size=0
        size+=1+v
    if lo<len(lengths):yield lo,len(lengths)

def span(f,n,lengths,groups,name,limit):
    i=groups[0][0]
    j=groups[-1][1]
    desc=f"theorem {name} : rule{n}.Span {i} {j-i} := "
    if len(groups)>1:
        mid=len(groups)//2
        span(f,n,lengths,groups[:mid],name+'l',limit)
        span(f,n,lengths,groups[mid:],name+'r',limit)
        print(desc+f"{name}l.merge {name}r",file=f)
    elif j-i==1 and lengths[i]>limit:
        test=f'rule{n}.query (Pack.kind ({i}%3)) ({i}/3)'
        intervals(f,name+'c',test,0,lengths[i],step=limit)
        print(desc+f"Rules.Span.one {name}c (by decide +kernel)",file=f)
    else:
        print(desc+"by\n  apply Rules.Span.pack\n  apply Pack.valid\n  decide +kernel",file=f)

def check(n,lengths,count):
    limit=64 if n==1 else 192
    with (OUT/f'Open{n}.lean').open('w') as f:
        header(f,[f'Generated.Rule{n}'])
        span(f,n,lengths,list(grouping(lengths,limit)),f'span{n}',limit)
        print(f'theorem answers{n} : rule{n}.Valid := span{n}.valid',file=f)
        intervals(f,'root'+str(n),'rootTest rule'+str(n)+'.parent',0,count,128)
        print('end Ratio.Band',file=f)


    # Bound memory and retain checkpoints on the long proofs. Split
    # only at theorem boundaries and import all earlier pieces in order.
    if n != 2:
        src=OUT/f'Open{n}.lean'
        parts=src.read_text().split('\ntheorem ')[1:]
        batches=[]
        cost=0
        for part in parts:
            if not batches or cost>=160:
                batches.append([])
                cost=0
            batches[-1].append(part)
            cost+=part.count('decide +kernel')
        if len(batches)>1:
            prev=f'Rule{n}'
            for b,batch in enumerate(batches):
                cur=f'Open{n}' if b+1==len(batches) else f'Block{n}_{b}'
                with (OUT/f'{cur}.lean').open('w') as f:
                    header(f,['Generated.'+prev])
                    if n != 4:
                        print('set_option Elab.async false',file=f)
                    print('theorem '+'\ntheorem '.join(batch),end='',file=f)
                    if cur!=f'Open{n}':
                        print('\nend Ratio.Band',file=f)
                prev=cur

def run():
    classes,pending,tops,acts=programs()
    for n in range(1,35):
        tasks(n,pending[n])
        lengths=rule(n,acts[n-1])
        check(n,lengths,len(pending[n]))
        print('Step',n,'tests',sum(lengths),flush=True)
    assert all(not any(p) for p in pending[35:])
if __name__=="__main__": run()
