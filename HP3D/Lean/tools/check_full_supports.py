"""Check the raw larger-match graph tables against physical word counts
and the polarization of the independently expanded contact products."""
from check_compact_outer import replay,graph
from pattern_pairs_checks import payments
import group_prices as gp
import isolated_prices as iso
import loss_prices as loss
import upper_prices as up


def verify(key,band,t,arcs):
    rows=list(payments(band,t))
    assert len(rows)==2948
    j=0
    for u,cut in enumerate([10,21,35,67]):
        end=sum(67-i for i in range(cut))
        replay(f"Full{key}G{u}",rows[j:end],arcs)
        j=end
    assert j==2278
    replay(f"Full{key}B",rows[j:],arcs)


def run(active):
    arcs=graph()
    tables=gp.pp.prices()
    for group in (iso.read(),up.read()):
        tables.update({k:t for k,(t,c) in group.items()})
    tables[loss.vp.BAND]=loss.read()[0]
    for k,b in zip("ACDEFG",gp.pp.zm.BANDS,strict=True):
        if k in active:
            verify(k,b,tables[b],arcs)


if __name__=="__main__":
    run("ACDEFG")
