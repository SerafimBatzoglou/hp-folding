"""Additional strip paths with specified one-P positions."""
from fold import score,split
from relay import relay,library,assemble
from shift import solve as previous
from terraces import near
from two_ends import expand

# A two-digit point is (local x, depth). A single point is a one-P site.
# Two entrances with a direction denote a ladder for ANY positive length.
LEFT=(-1,0)
RIGHT=(1,0)
OUT=(0,1)
TABLE={
    64:('00 11 22 32 31 21 10 20 30',
        {0:'01',1:('12','23',LEFT),2:('33','43',OUT),3:('42','41',RIGHT)}),
    66:('00 11 22 32 42 31 21 10 20 30',
        {0:'01',1:'12',2:('23','33',OUT),3:('43','53',OUT),4:('52','41',RIGHT)}),
    74:('00 10 20 31 21 11 01 12 22 32 42 30',
        {6:('-11','02',LEFT),7:('13','23',OUT),8:'33',
         9:('43','53',OUT),10:('52','41',RIGHT)}),
    75:('00 10 20 31 21 11 01 02 12 22 32 42 30',
        {6:('-11','-12',LEFT),7:('03','13',OUT),8:'23',9:'33',
         10:('43','53',OUT),11:('52','41',RIGHT)}),
}


def point(code):
    return int(code[:-1]),int(code[-1])


def make(path,lanes):
    points=list(map(point,path.split()))
    specs=[None]*(len(points)-1)
    bits=need=0
    for i,lane in lanes.items():
        bits|=1<<i
        if isinstance(lane,str):
            need|=1<<i
            p=point(lane)
            # Only the single site is read. The eligibility test requires m=1.
            specs[i]=(p,p,p,(0,0))
        else:
            a,b,u=lane
            a,b=point(a),point(b)
            specs[i]=(a if near(a,points[i+1]) else b,a,b,u)
    return bits,need,points,specs


EXTRA={j:make(*data) for j,data in TABLE.items()}


def blocks(runs):
    if len(runs)<152 or len(runs)%38:
        return None
    ids=[64,64]
    for i in range(0,len(runs),38):
        group=runs[i+24:i+38]
        if any(runs[i:i+24]) or not all(group) or group[2]!=1 or group[10]!=1:
            return None
        if group[3]==1:
            ids.extend((75,0,64,90))
        elif group[9]==1:
            ids.extend((74,0,66,90))
        else:
            return None
    ids[-2:]=[0,0]
    records=[]
    pos=0
    for j in ids:
        k=len(library(True)[j][1])
        x=sum(1<<a for a,g in enumerate(runs[pos:pos+k-1]) if g)
        records.append((j,x))
        pos+=k
    return records


def block_fold(s,records):
    lead,runs,tail=split(s)
    points,specs=assemble(records,True,EXTRA)
    h=len(runs)+1
    x,y,z=points[h-1]
    return ([(0,0,i) for i in range(-lead,0)]+expand(points[:h],specs[:h-1],runs)+
            [(x,y,z-i-1) for i in range(tail)])


def solve(s):
    best=previous(s)
    if s.count('H')<141:
        return best
    candidates=[best,relay(s,True,EXTRA)]
    records=blocks(split(s)[1])
    if records:
        candidates.append(block_fold(s,records))
    return max(candidates,key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
