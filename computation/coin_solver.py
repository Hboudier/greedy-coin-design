#!/usr/bin/env python3
"""Exact greedy coin research. Python 3.10+, standard library except plots.

Search decisions and ties use exact integers. Batch results explicitly distinguish
certified global optima from uncertified window minima.
Legacy run: python coin_solver.py --output results
Batch run: python coin_solver.py batch --k 2 --range 2 10000 1 --output batch_results
Use: python coin_solver.py batch --help
"""
from __future__ import annotations
import argparse
import sys
import csv
import itertools
import json
import math
from pathlib import Path
import random
import time
from fractions import Fraction


def greedy(n: int, coins: tuple[int, ...]) -> int:
    result = 0
    for coin in reversed(coins):
        q, n = divmod(n, coin)
        result += q
    return result


def total_two(n: int, a: int) -> int:
    q, r = divmod(n, a)
    return a*q*(q-1)//2 + q*a*(a-1)//2 + q*r + r*(r-1)//2


def total(n: int, coins: tuple[int, ...]) -> int:
    """Sum of greedy counts on range(n); valid even when some coins >= n."""
    if n <= 1:
        return 0
    if len(coins) == 1:
        return n*(n-1)//2
    if len(coins) == 2:
        return total_two(n, coins[1])
    a = coins[-1]
    q, r = divmod(n, a)
    return (a*q*(q-1)//2 + q*r + q*total(a, coins[:-1])
            + total(r, coins[:-1]))


def nthroot_floor(n: int, k: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**k <= n else lo


def geometric(n: int, k: int, ceiling: bool = True) -> tuple[int, ...]:
    q = nthroot_floor(n, k)
    if ceiling and q**k < n:
        q += 1
    return tuple(q**i for i in range(k))


def admissible(n: int, k: int, coins: tuple[int, ...]) -> bool:
    return (len(coins) == k and coins[0] == 1 and coins[-1] <= n
            and all(a < b for a,b in zip(coins, coins[1:])))


def solve(n: int, k: int, convention: str = 'zero') -> dict:
    if not 2 <= k <= n:
        raise ValueError('Require 2 <= k <= N')
    start = time.perf_counter()
    best = None
    winners = []
    evaluated = 0
    if k == 2 and convention == 'zero':
        # Within each constant floor(N/a) cell, S_N(1,a) is strictly increasing.
        candidates = []
        a = 2
        while a <= n:
            candidates.append((1,a))
            a = n//(n//a)+1
        method = 'certified quotient-cell enumeration'
    else:
        candidates = ((1,)+c for c in itertools.combinations(range(2,n+1), k-1))
        method = 'exhaustive enumeration'
    for c in candidates:
        value = total(n,c)
        if convention == 'one':
            value += greedy(n,c)
        evaluated += 1
        if best is None or value < best:
            best, winners = value, [c]
        elif value == best:
            winners.append(c)
    t = n**(1/k)
    normalized = [[c[i]/t**i for i in range(k)] for c in winners]
    logs = [[math.log(x)/math.log(n) for x in c] for c in winners]
    ratios = [[b/a for a,b in zip(c,c[1:]+(n,))] for c in winners]
    return dict(N=n,k=k,convention=convention,S=best,F=best/n,
                scaled_cost=best/n/t,optimizers=winners,
                normalized_denominations=normalized,log_exponents=logs,
                consecutive_ratios_including_endpoint=ratios,
                evaluated=evaluated,method=method,seconds=time.perf_counter()-start)


def exact_audit(n: int, c: tuple[int,...]) -> None:
    k = len(c)
    f = Fraction(total(n,c),n)
    ratios = [Fraction(b,a) for a,b in zip(c,c[1:]+(n,))]
    for i,r in enumerate(ratios):
        assert r <= 1+2**(k-i)*f, (n,c,'coercivity',i)
    error_bound = sum((sum(ratios[:j])/4+Fraction(1,8))/ratios[j]
                      for j in range(1,k))
    assert abs(f-sum((r-1)/2 for r in ratios)) <= error_bound
    for j in range(1,k):
        a, L = c[j], (c[j+1] if j+1<k else n)
        r = L%a
        # Exact TV distance of (uniform on range(L)) mod a from uniform range(a).
        tv = Fraction(r*(a-r),a*L)
        assert tv <= Fraction(a,4*L)
    if k == 2:
        a = c[1]; r = n%a
        formula = (Fraction(n,a)+a-2)/2-Fraction((a-1)*r*(a-r),2*a*n)
        assert f == formula


def validate() -> dict:
    started = time.perf_counter()
    checked = 0
    first_convention_difference = None
    first_tie = None
    for n in range(2,31):
        for k in range(2,min(5,n)+1):
            best0 = best1 = None
            win0, win1 = [], []
            for tail in itertools.combinations(range(2,n+1),k-1):
                c = (1,)+tail
                value = total(n,c)
                assert value == sum(greedy(x,c) for x in range(n))
                exact_audit(n,c)
                checked += 1
                plus = value+greedy(n,c)
                if best0 is None or value < best0: best0,win0 = value,[c]
                elif value == best0: win0.append(c)
                if best1 is None or plus < best1: best1,win1 = plus,[c]
                elif plus == best1: win1.append(c)
            if win0 != win1 and first_convention_difference is None:
                first_convention_difference = dict(N=n,k=k,S_zero=best0,S_one=best1,
                                                  zero=win0,one=win1)
            if k == 2:
                fast = solve(n,k)
                assert fast['S'] == best0 and fast['optimizers'] == win0
                if len(win0)>1 and first_tie is None:
                    first_tie = dict(N=n,S=best0,optimizers=win0)
    rng = random.Random(20261117)
    for _ in range(5000):
        n = rng.randint(10,10**7); k = rng.randint(2,8)
        c = (1,)+tuple(sorted(rng.sample(range(2,n+1),k-1)))
        exact_audit(n,c)
    # Exhaustive extra check of quotient-cell reduction.
    for n in range(2,2001):
        values = [(total_two(n,a),a) for a in range(2,n+1)]
        best = min(v for v,a in values)
        assert solve(n,2)['optimizers'] == [(1,a) for v,a in values if v==best]
    # Direct arithmetic check of the upper construction, including non-powers.
    for k in range(2,9):
        for n in [k,30,100,12345,(2*k)**k,(2*k)**k+1,10**12+39]:
            c = geometric(n,k)
            if admissible(n,k,c):
                q=c[1]
                assert 2*total(n,c) <= n*k*(q-1)
    assert solve(6,2)['optimizers'] == [(1,2),(1,3),(1,4)]
    best_divisible = min(total(100,(1,a,b))
                         for a in range(2,100) for b in range(2*a,101,a))
    assert best_divisible == 550
    return dict(exhaustive_systems=checked,exhaustive_N_max=30,exhaustive_k_max=5,
                randomized_exact_audits=5000,random_seed=20261117,
                quotient_reduction_full_check_N_max=2000,
                first_convention_difference=first_convention_difference,
                first_two_coin_tie=first_tie,seconds=time.perf_counter()-started,
                passed=True)


def comparisons(n: int,k: int) -> list[dict]:
    rounded = tuple(nthroot_floor(n**i,k) for i in range(k))
    irregular = tuple((17**i*nthroot_floor(n**i,k))//10**i for i in range(k))
    unequal = tuple(nthroot_floor(n**i,k+1) for i in range(k))
    families = [('rounded_geometric',rounded),('divisible_floor_base',geometric(n,k,False)),
                ('divisible_ceiling_base',geometric(n,k)),('unbalanced_constants',irregular),
                ('unequal_exponents',unequal)]
    if admissible(n,k,rounded):
        for i in range(1,k):
            for shift in [-1,1]:
                c=list(rounded);c[i]+=shift
                families.append((f'rounded_c{i+1}_{shift:+}',tuple(c)))
    return [dict(N=n,k=k,family=name,coins=c,S=total(n,c),
                 F=total(n,c)/n,scaled_cost=total(n,c)/n/n**(1/k))
            for name,c in families if admissible(n,k,c)]


def plot(records: list[dict],out: Path) -> None:
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes = plt.subplots(1,2,figsize=(12,4.4),layout='constrained')
    colors = {2:'#146d8b',3:'#c76b26',4:'#6951a5',5:'#487839'}
    for k in sorted(set(r['k'] for r in records)):
        rows=[r for r in records if r['k']==k]
        axes[0].plot([r['N'] for r in rows],[r['scaled_cost'] for r in rows],
                     'o-',label=f'k={k}',color=colors[k])
        axes[0].axhline(k/2,color=colors[k],linestyle=':',alpha=.6)
    rows=[r for r in records if r['k']==3]
    for i,color in [(1,colors[2]),(2,colors[3])]:
        lo=[min(x[i] for x in r['normalized_denominations']) for r in rows]
        hi=[max(x[i] for x in r['normalized_denominations']) for r in rows]
        xs=[r['N'] for r in rows]
        axes[1].plot(xs,lo,'o-',color=color,label=f'c{i+1} / N^({i}/3)')
        axes[1].fill_between(xs,lo,hi,alpha=.2,color=color,label='all ties' if i==1 else None)
    axes[1].axhline(1,color='#555555',linestyle=':')
    axes[0].set_title('Certified optimal average costs')
    axes[0].set_ylabel('F* / N^(1/k); dotted lines: k/2')
    axes[1].set_title('Normalized optimal denominations, k=3')
    for ax in axes:
        ax.set_xscale('log');ax.set_xlabel('N');ax.grid(alpha=.2);ax.legend()
    fig.savefig(out/'certified_results.png',dpi=180)
    fig.savefig(out/'certified_results.pdf')
    plt.close(fig)


def main() -> None:
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path,default=Path('results'))
    p.add_argument('--skip-validation',action='store_true')
    args=p.parse_args();out=args.output;out.mkdir(parents=True,exist_ok=True)
    if not args.skip_validation:
        validation=validate()
        (out/'validation.json').write_text(json.dumps(validation,indent=2)+'\n')
        print('Validation:',json.dumps(validation),flush=True)
    cases = {2:[10,30,100,300,1000,10000,1000000],
             3:[30,100,300,1000,3000],4:[30,60,100,200],5:[30,60]}
    records=[];compare=[]
    for k,ns in cases.items():
        for n in ns:
            r=solve(n,k);records.append(r);compare.extend(comparisons(n,k))
            print(json.dumps({key:r[key] for key in ['N','k','S','F','scaled_cost',
                              'optimizers','evaluated','seconds']}),flush=True)
            (out/'certified_optima.json').write_text(json.dumps(records,indent=2)+'\n')
    (out/'comparison_systems.json').write_text(json.dumps(compare,indent=2)+'\n')
    second_order=[]
    for m in [10,30,100,300,1000,3000]:
        for n in [m*m,m*m+m//2]:
            r=solve(n,2);t=math.sqrt(n);phase=2*t-math.floor(2*t)
            predicted=t-1-phase*(1-phase)/2
            second_order.append(dict(N=n,F=r['F'],optimizers=r['optimizers'],
                correction=r['F']-t,predicted=predicted,error=r['F']-predicted))
    (out/'two_coin_second_order.json').write_text(json.dumps(second_order,indent=2)+'\n')
    with (out/'certified_optima.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['N','k','S','F','F_over_N_root','all_optimizers','method'])
        for r in records:w.writerow([r['N'],r['k'],r['S'],r['F'],r['scaled_cost'],
                                    json.dumps(r['optimizers']),r['method']])
    plot(records,out)



def certified_search(n: int, k: int) -> dict:
    """Global branch-and-bound; integer comparisons; retains all ties."""
    if not 2 <= k <= n:
        raise ValueError('Require 2 <= k <= N')
    seeds = [tuple(range(1,k+1)), geometric(n,k,False), geometric(n,k,True)]
    best = min(total(n,c) for c in seeds if admissible(n,k,c))
    winners=[]; nodes=leaves=prunes=0; start=time.perf_counter()
    def dfs(c):
        nonlocal best,winners,nodes,leaves,prunes
        nodes+=1; j=len(c)
        if j>=2 and n*total(c[-1],c[:-1]) > best*c[-1]*2**(k-j+1):
            prunes+=1; return
        num=c[-1]; den=1
        for i in range(j,k+1): num*=n+2**(k-i+1)*best; den*=n
        if num<n*den: prunes+=1; return
        if j==k:
            leaves+=1; s=total(n,c)
            if s<best: best=s; winners=[c]
            elif s==best: winners.append(c)
            return
        high=min(n-(k-j-1),c[-1]*(n+2**(k-j+1)*best)//n)
        num=den=1
        for i in range(j+1,k+1): num*=n+2**(k-i+1)*best; den*=n
        low=max(c[-1]+1,(n*den+num-1)//num)
        for v in range(low,high+1): dfs(c+(v,))
    dfs((1,))
    return dict(N=n,k=k,S=best,F=best/n,optimizers=winners,certified=True,
                method='certified branch-and-bound',evaluated=leaves,nodes=nodes,
                prunes=prunes,seconds=time.perf_counter()-start)


def solve_two_five(n: int) -> dict:
    """Exact O(1)-candidate solver; interval membership uses integer squares."""
    if n<2: raise ValueError('N must be at least 2')
    m=math.isqrt(n); start=time.perf_counter()
    candidates=[a for a in range(max(2,m-2),min(n,m+2)+1)
                if (a-2)**2<=n<=(a+2)**2]
    values=[(total_two(n,a),a) for a in candidates]
    best=min(s for s,a in values)
    return dict(N=n,k=2,S=best,F=best/n,optimizers=[(1,a) for s,a in values if s==best],
                certified=True,method='certified five-candidate theorem',
                evaluated=len(values),seconds=time.perf_counter()-start)


def window_search(n: int, k: int, width: float=6, max_evaluations: int=5000000) -> dict:
    """Uncertified denomination window, rounded outward; all ties INSIDE window."""
    if not 2<=k<=n or width<=0: raise ValueError('Invalid N, k, or width')
    t=n**(1/k); start=time.perf_counter()
    ranges=[range(max(i+2,math.floor(t**(i+1)-width*t**i)),
                  min(n,math.ceil(t**(i+1)+width*t**i))+1) for i in range(k-1)]
    size=math.prod(map(len,ranges))
    if size>max_evaluations:
        raise ValueError(f'Window has {size:,} Cartesian candidates, above --max-evaluations={max_evaluations:,}; reduce width/N or explicitly raise the limit')
    best=None; winners=[]; evaluated=0
    for tail in itertools.product(*ranges):
        c=(1,)+tail
        if not admissible(n,k,c): continue
        s=total(n,c); evaluated+=1
        if best is None or s<best: best=s; winners=[c]
        elif s==best: winners.append(c)
    if best is None: raise ValueError('Window contains no admissible system')
    return dict(N=n,k=k,S=best,F=best/n,optimizers=winners,certified=False,
                method='UNCERTIFIED window',width=width,
                window_endpoints=[[r.start,r.stop-1] for r in ranges],
                evaluated=evaluated,seconds=time.perf_counter()-start)


def periodic_p(x):
    f=x-math.floor(x); return f*(1-f)


def enrich_record(r: dict) -> dict:
    n,k=r['N'],r['k']; t=n**(1/k)
    # Only displays/plots use floats. Search and equality decisions are exact.
    shift=k*t-(k-1)/2; d=shift-round(shift)
    phase_formula=k*t/2-(5*k-1)/8+d*d/(2*(k-1))
    new=phase_formula
    if k==2:
        t=math.sqrt(n); m=math.isqrt(n); vals=[]
        for a in range(max(2,m-2),min(n,m+2)+1):
            if not (a-2)**2<=n<=(a+2)**2: continue
            delta=a-t; u=a+n/a
            vals.append((u-periodic_p(u))/2-1+(1-2*delta)/(2*t)*periodic_p(u))
        new=min(vals)
    leading=k*t/2; old=phase_formula if k==2 else leading
    rs=[[b/a for a,b in zip(c,c[1:]+type(c)([n]))] for c in r['optimizers']]
    r.update(t=t,leading=leading,old_formula=old,phase_formula=phase_formula,new_formula=new,
             old_error=r['F']-old,new_error=r['F']-new,
             scaled_new_error=(n if k==2 else t)*(r['F']-new),
             gap=leading-r['F'],phase=shift-math.floor(shift),
             tie_count=len(r['optimizers']),scaled_cost=r['F']/t,
             max_ratio_shift=max(abs(x-t) for ratios in rs for x in ratios),
             normalized_denominations=[[c[i]/t**i for i in range(k)] for c in r['optimizers']])
    return r


def batch_plots(records, out):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False})
    for k in sorted({r['k'] for r in records}):
        rows=sorted((r for r in records if r['k']==k),key=lambda r:r['N'])
        fig,axes=plt.subplots(2,2,figsize=(12,8),layout='constrained')
        colors={True:'#126a88',False:'#d15c32'}
        for cert in (True,False):
            rr=[r for r in rows if r['certified']]
            if not cert: rr=[r for r in rows if not r['certified']]
            if not rr: continue
            lab='Certified optimum' if cert else 'Window candidate (uncertified)'
            style=dict(s=13,color=colors[cert],alpha=.65,label=lab,rasterized=True)
            axes[0,0].scatter([r['N'] for r in rr],[r['gap'] for r in rr],**style)
            axes[0,1].scatter([r['phase'] for r in rr],[r['gap'] for r in rr],**style)
            axes[1,0].scatter([r['N'] for r in rr],[r['scaled_new_error'] for r in rr],**style)
            axes[1,1].scatter([r['N'] for r in rr],[r['max_ratio_shift'] for r in rr],**style)
        phase=[i/500 for i in range(501)]
        theoretical=[(5*k-1)/8-min(x,1-x)**2/(2*(k-1)) for x in phase]
        axes[0,1].plot(phase,theoretical,color='#171b24',lw=1.7,label='Proved phase limit')
        lo=(5*k-1)/8-1/(8*(k-1)); hi=(5*k-1)/8
        for y in (lo,hi): axes[0,0].axhline(y,color='#888888',ls='--',lw=1)
        axes[0,0].set(title='Bounded correction to the leading cost',ylabel='k t / 2 − computed F',xlabel='N')
        axes[0,1].set(title='Phase dependence',ylabel='k t / 2 − computed F',xlabel='fractional part of k t − (k−1)/2')
        axes[1,0].set(title='Error after the new expansion',ylabel=('N × (F − new formula)' if k==2 else 't × (F − phase formula)'),xlabel='N')
        axes[1,1].set(title='Largest ratio shift among recorded ties',ylabel='max |ratio − t|',xlabel='N')
        for ax in (axes[0,0],axes[1,0],axes[1,1]): ax.set_xscale('log')
        for ax in axes.flat: ax.grid(alpha=.18); ax.legend(fontsize=8)
        fig.suptitle(f'Greedy denomination optimization · k={k} · {len(rows):,} N-values',fontsize=15)
        for ext in ('png','pdf'): fig.savefig(out/f'batch_k{k}.{ext}',dpi=170)
        plt.close(fig)


def batch_main(argv=None):
    p=argparse.ArgumentParser(description='Batch exact/certified/windowed searches; saves CSV, JSONL, summary and graphs. Multiple N selectors are combined and deduplicated.')
    p.add_argument('--k',type=int,nargs='+',default=[2,3])
    p.add_argument('--values',type=int,nargs='+',default=[])
    p.add_argument('--range',dest='linear',type=int,nargs=3,metavar=('START','STOP','STEP'),help='Inclusive integer range')
    p.add_argument('--logspace',type=int,nargs=3,metavar=('START','STOP','COUNT'))
    p.add_argument('--random',type=int,nargs=3,metavar=('LOW','HIGH','COUNT'))
    p.add_argument('--phase-grid',type=int,nargs=2,metavar=('PERIOD','COUNT'),help='For each k sample N=round(((PERIOD+phi+(k-1)/2)/k)^k), phi equally spaced in [0,1).')
    p.add_argument('--seed',type=int,default=20261117)
    p.add_argument('--method',choices=['auto','certified','window','exhaustive'],default='auto')
    p.add_argument('--width',type=float,default=6)
    p.add_argument('--certified-max',type=int,help='Auto-method cutoff; defaults k3:1000, k4:100, k5:35; larger k:k')
    p.add_argument('--max-evaluations',type=int,default=5000000,help='Guard on size of an uncertified Cartesian window')
    p.add_argument('--output',type=Path,default=Path('batch_results'))
    p.add_argument('--resume',action='store_true',help='Reuse JSONL only if run configuration is unchanged')
    p.add_argument('--no-plots',action='store_true')
    args=p.parse_args(argv)
    if any(k<2 for k in args.k): p.error('All k must be at least 2')
    ns=set(args.values)
    if args.linear:
        a,b,s=args.linear
        if a<2 or b<a or s<1: p.error('Invalid --range')
        ns.update(range(a,b+1,s))
    if args.logspace:
        a,b,c=args.logspace
        if a<2 or b<a or c<2: p.error('Invalid --logspace')
        ns.update(round(math.exp(math.log(a)+(math.log(b)-math.log(a))*i/(c-1))) for i in range(c))
    if args.random:
        a,b,c=args.random
        if a<2 or b<a or not 0<c<=b-a+1: p.error('Invalid --random')
        ns.update(random.Random(args.seed).sample(range(a,b+1),c))
    if any(n<2 for n in ns): p.error('All N must be at least 2')
    if not ns and not args.phase_grid: p.error('Supply at least one N selector')
    if args.phase_grid and (args.phase_grid[0]<1 or args.phase_grid[1]<2): p.error('Invalid --phase-grid')
    cases=set((n,k) for k in args.k for n in ns if n>=k)
    if args.phase_grid:
        period,count=args.phase_grid
        for k in args.k:
            for i in range(count):
                n=round(((period+i/count+(k-1)/2)/k)**k)
                if n>=k: cases.add((n,k))
    out=args.output; out.mkdir(parents=True,exist_ok=True)
    config={key:str(val) if isinstance(val,Path) else val for key,val in vars(args).items() if key not in ('resume','no_plots')}
    records=[]; path=out/'batch.jsonl'; manifest=out/'config.json'
    if args.resume and path.exists():
        if not manifest.exists() or json.loads(manifest.read_text())!=config:
            p.error('Resume configuration differs; use a new output directory or the original arguments')
        records=[json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    elif path.exists(): p.error('Output contains batch.jsonl; use --resume or a new output directory')
    manifest.write_text(json.dumps(config,indent=2)+'\n')
    done={(r['N'],r['k']) for r in records}; started=time.perf_counter()
    with path.open('a',encoding='utf-8') as stream:
        for index,(n,k) in enumerate(sorted(cases,key=lambda c:(c[1],c[0])),1):
            if (n,k) in done: continue
            method=args.method
            if k==2 and method in ('auto','certified'): r=solve_two_five(n)
            else:
                if method=='auto': method='certified' if n<=(args.certified_max if args.certified_max is not None else {3:1000,4:100,5:35}.get(k,k)) else 'window'
                if method=='certified': r=certified_search(n,k)
                elif method=='window': r=window_search(n,k,args.width,args.max_evaluations)
                else:
                    r=solve(n,k);r['certified']=True
            enrich_record(r); records.append(r)
            stream.write(json.dumps(r)+'\n'); stream.flush()
            if index%25==0 or index==len(cases):
                print(json.dumps(dict(progress=index,total=len(cases),N=n,k=k,method=r['method'],F=r['F'],elapsed_seconds=round(time.perf_counter()-started,3))),flush=True)
    records.sort(key=lambda r:(r['k'],r['N']))
    fields=['N','k','certified','method','S','F','leading','old_formula','phase_formula','new_formula','old_error','new_error','scaled_new_error','gap','phase','max_ratio_shift','tie_count','optimizers','evaluated','seconds']
    with (out/'batch.csv').open('w',newline='',encoding='utf-8') as f:
        writer=csv.DictWriter(f,fieldnames=fields,extrasaction='ignore'); writer.writeheader()
        for r in records: writer.writerow({**r,'optimizers':json.dumps(r['optimizers'])})
    summary=[]
    for k in sorted({r['k'] for r in records}):
        rr=[r for r in records if r['k']==k]; large=[r for r in rr if r['N']>=max(x['N'] for x in rr)/10]
        summary.append(dict(k=k,count=len(rr),N_min=min(r['N'] for r in rr),N_max=max(r['N'] for r in rr),certified_count=sum(r['certified'] for r in rr),window_count=sum(not r['certified'] for r in rr),evaluated=sum(r['evaluated'] for r in rr),max_abs_scaled_new_error=max(abs(r['scaled_new_error']) for r in rr),large_N_gap_range=[min(r['gap'] for r in large),max(r['gap'] for r in large)]))
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('SUMMARY',json.dumps(summary),flush=True)
    if not args.no_plots: batch_plots(records,out)


if __name__ == '__main__':
    if len(sys.argv)>1 and sys.argv[1]=='batch':
        batch_main(sys.argv[2:])
    else:
        main()
