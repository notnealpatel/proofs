"""Adaptive checkpoint selection; fixed rule in plan_extlane_01a175cf.txt. Import inert."""
from fractions import Fraction
from pathlib import Path
import json
import argparse
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scout", type=Path)
    parser.add_argument("terrain", type=Path)
    parser.add_argument("selection", type=Path)
    parser.add_argument("checkpoints", type=Path)
    args=parser.parse_args()
    p=args.scout
    with p.open() as f:
        keys=next(f).split(); rows=[dict(zip(keys,map(int,line.split()))) for line in f]
    candidates=[r for r in rows if r['n']>61898]
    if any(r['eligible_capacity']==0 for r in candidates):
        raise RuntimeError('zero neighborhood capacity: revise selection to immediate singleton obstruction')
    key=lambda r:(Fraction(r['demand'],r['eligible_capacity']),-r['n'])
    ordered=sorted(candidates,key=key,reverse=True)
    high=sorted((r for r in candidates if r['height']>=100),key=key,reverse=True)
    records=[r for r in candidates if r['height']>r['prior_record_height']]
    selected={r['n']:['new_record'] for r in records[:3]}
    for label,r in [('max_singleton_ratio',ordered[0]),('max_height_ge100_ratio',high[0])]:
        selected.setdefault(r['n'],[]).append(label)
    with args.terrain.open() as f:
        heights=[0]+[int(line.split()[1]) for line in f]
    N=len(heights)-1
    cp=sorted({61898}|{max(61898,min(N,n+offset)) for n in selected for offset in (-1,0,256)})
    assert len(cp)<=16
    def enrich(r):
        r=dict(r);r['singleton_ratio_exact']=str(Fraction(r['demand'],r['eligible_capacity']));r['singleton_ratio_decimal']=r['demand']/r['eligible_capacity'];return r
    chosen=[]
    byn={r['n']:r for r in candidates}
    for n,why in sorted(selected.items()):
        r=enrich(byn[n]);r['reasons']=why;r['heights_n_minus8_to_plus8']=[[i,heights[i]] for i in range(n-8,min(N,n+8)+1)];chosen.append(r)
    out={'scanned_horizon':N,'scanned_spikes':len(rows),'extension_spikes':len(candidates),'checkpoints':cp,'records_beyond61898':[enrich(r) for r in records],'chosen_events':chosen,'top20_all_ratios':[enrich(r) for r in ordered[:20]],'top20_height_ge100_ratios':[enrich(r) for r in high[:20]],'selection_note':'Adaptive finite singleton scan; no assertion about tightest nonempty Hall subset.'}
    target=args.selection;target.write_text(json.dumps(out,indent=2)+'\n')
    args.checkpoints.write_text(','.join(map(str,cp))+'\n')
    print(json.dumps({k:out[k] for k in ('scanned_horizon','scanned_spikes','extension_spikes','checkpoints','records_beyond61898','chosen_events')},indent=2))
if __name__=='__main__':main()
