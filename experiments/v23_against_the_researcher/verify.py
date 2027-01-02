"""Public checks for Against the Researcher. Python 3.10+, no network or writes."""
import csv
import json
import re
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
OLD = HERE.parent / "v12_against_the_rule"
HISTORY = HERE.parent / "v22_lossless_after_loss/data/05-rule73.csv"


def table(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream))


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def local(a, b, c):
    return (73 >> (4*a + 2*b + c)) & 1


def step(window):
    return [local(*triple) for triple in zip(window, window[1:], window[2:])]


def fixed_checks():
    labels = table(OLD / "classification/classification.csv")
    raw = table(OLD / "whatever/results/rules.csv")
    for records in [labels, raw]:
        check(sorted(int(r["rule"]) for r in records) == list(range(256)), "rule list")
    status = {int(r["rule"]): r["walk"] for r in labels}
    check([list(status.values()).count(x) for x in ("yes", "no", "open")] == [223, 32, 1]
          and status[73] == "open", "labels")
    for i, j, expected in [(1,2,[0,32,0]), (1,3,[0,32,0]), (1,4,[0,32,1]), (3,4,[0,28,1])]:
        grown = [status[int(r["rule"])] for r in raw if int(r[f"at{j}"]) > int(r[f"at{i}"])]
        totals = [grown.count(x) for x in ("yes","no","open")]
        check(totals == expected, (i,j,totals))
        print("I", 128*2**i, 128*2**j, totals)
    far = {int(r["unit"]): r for r in table(OLD / "whatever/results/far73.csv")}
    for k, t, x, size in [(12,4986656,2671930,92), (6,4986658,2671931,89), (2,4986661,2671933,85)]:
        check(tuple(int(far[k][key]) for key in ("step","place","at5")) == (t,x,size), k)
    # A local check of the periodic interiors, not a replay of all 6.4M steps.
    def sample(k, size):
        return [int(c == "#") for c in (far[k]["word"] * (1+size//k))[:size]]
    for i, j, dt in [(12,6,2), (6,2,3)]:
        src = sample(i, int(far[i]["at5"]))
        dst = sample(j, int(far[j]["at5"]))
        for _ in range(dt):
            src = step(src)
        off = int(far[i]["place"]) + dt - int(far[j]["place"])
        check(off >= 0 and src == dst[off:off+len(src)], "record overlap")
    sequence = [round(100/(1+2**(-(1.18**n))),2) for n in (0,2,3,6,10)]
    check(sequence == [66.67,72.41,75.75,86.66,97.41], sequence)
    print("II", sequence)


def report_checks():
    pilots = table(DATA/"pilot.csv")
    check(len(pilots) == 6, "pilot count")
    for key, expected in [("yes_initial_pct",60), ("yes_final_pct",2)]:
        a,b = [int(r[key]) for r in pilots if r["experiment"] == "III"]
        check(a-b == expected, key)
    for paper in ("1","0"):
        obs = [r for r in pilots if r["experiment"]=="IV" and r["paper"]==paper]
        check(len(obs)==2 and sum(int(r["yes_first_pct"]) for r in obs)==5, obs)
    check([r["case"] for r in pilots if not r["yes_final_pct"]]==["B"], "withdrawal")
    check(len(table(HISTORY)) == 21, "history")
    print("III–IV: recorded estimates only; no AI rerun")
    scores = table(DATA/"scores.csv")
    extra = table(DATA/"extra.csv")
    responses = json.loads((DATA/"responses.json").read_text(encoding="utf-8"))
    check(len(scores)==6 and len(extra)==4 and len(responses)==10, "sample sizes")
    check({r["id"] for r in scores+extra} == set(responses), "identifiers")
    for cohort, observed, names in [(scores, "shift", {"17","36","42"}), (extra, "subwords", {"21","74"})]:
        check({r["id"] for r in cohort if r["paper"]=="1"} == names, names)
        for r in cohort:
            text = responses[r["id"]]
            check(r["first_method"] == observed and text["initial"], r)
            check(bool(text.get("followup")) == (observed=="shift"), r)
    code = {}
    for r in scores:
        d,rp,s,e,both = [int(r[k]) for k in ("D","R","S","E_if_S_else_zero","R_S_E")]
        check(e<=s and both==rp*s*e, r)
        code[r["id"]] = (d,rp,s,e,both)
    for f in ["grade1.txt","grade2.txt"]:
        matches = re.findall(r"^(\d\d)\s+([01])\s+([01])\s+([01])\s+([01])\s+([01])",
                             (DATA/f).read_text(encoding="utf-8"), re.M)
        check(len(matches)==6 and {m[0]:tuple(map(int,m[1:])) for m in matches}==code, f)
    for paper, expected in [("1",[0,1,3,3,1]), ("0",[0,0,0,0,0])]:
        totals = list(map(sum,zip(*(code[r["id"]] for r in scores if r["paper"]==paper))))
        check(totals==expected, totals)
        print("V paper",paper,"D R S E RSE",totals)
    a,b=(DATA/"endings.txt").read_text(encoding="utf-8").splitlines()
    check(a.startswith(b) and a[len(b):].count("。")==1, "endings")
    print("VI: 6 shift / 4 subwords (labels only)")


def rows(end):
    # Bits 0..2t are the row. Outside it the uniform background is t mod 2.
    x=1
    for t in range(end+1):
        yield t,x
        y=(x<<2) | ((3 | (3<<(2*t+3))) if t%2 else 0)
        a,b,c=y,y>>1,y>>2
        x=(~(a|b|c) | (b & (a^c))) & ((1<<(2*t+3))-1)


def min_difference(word, n, shifts):
    return min((((word^(word>>q)) & ((1<<(n-q))-1)).bit_count(),q) for q in shifts)


def checks_73():
    wall = {8193:(9351,53,851),16383:(18711,49,1721),32763:(37431,53,3422)}
    sample = {8192:(9446,3496,2818),16384:(18808,7018,6388),32768:(37534,13970,13264)}
    all_shifts = {8192:(3516,12),16384:(7124,96),32767:(14212,12),32768:(14122,180)}
    checkpoints = dict(zip([2**j for j in range(8,16)], [13,13,13,21,21,23,25,25]))
    record=0
    early = [0]*128+[1]+[0]*128
    for t,x in rows(32768):
        n=2*t+1
        if t<=64:
            check(x==sum(v<<i for i,v in enumerate(early[128-2*t:129])), ("direct",t))
            early = step(early)
        # A run of m adjacent differences gives m+1 alternating cells.
        d=(x^(x>>1)) & ((1<<(n-1))-1)
        mask, span = d, 1
        while span*2 <= 2*record+1 and mask:
            mask &= mask>>span
            span *= 2
        if mask:
            length=1
            while d:
                length+=1
                d &= d>>1
            record=max(record,length//2)
        if t in checkpoints:
            check(record==checkpoints[t], ("alternating",t,record))
        if t in all_shifts:
            z=x ^ (((1<<n)-1) if t%2 else 0)
            count=z.bit_count()
            best=min((2*(count-(z & (z>>q)).bit_count()),q) for q in range(1,n+1))
            check(best==all_shifts[t], ("background",t,best))
            print("full",t,best)
        if t in sample:
            s=bin(x)[2:].zfill(n)
            words=len({s[i:i+64] for i in range(n-63)})
            shifts=min_difference(x,n,range(1,2049))[0]
            k=4*t//7
            inner=min_difference((x>>(t-k)) & ((1<<(2*k+1))-1),2*k+1,range(12,2041,12))[0]
            check((words,shifts,inner)==sample[t], ("sample",t))
            print("row",t,words,shifts,inner)
        if t in wall:
            k=4*((t-3)//7)-4
            s=bin(x)[2:].zfill(n)[t-k+1:t+k]
            width,longest,minimum=wall[t]
            check(len(s)==width,"wall")
            for m in [longest,longest+1]:
                repeats = len({s[i:i+m] for i in range(width-m+1)}) < width-m+1
                check(repeats == (m==longest), ("repeat",t,m))
            right=(x>>t)&((1<<k)-1)
            check(min_difference(right,k,range(1,k//2+1))[0]==minimum, ("right",t))
            print("walls",t,width,longest,minimum)


def edges():
    def outside(m):
        q,r=divmod(m,4)
        s="10000000"+"101011100000"*q+["","101","101000","101011101"][r]
        return list(map(int,s))
    for t,x in rows(87):
        if t in [9,12]:
            check((x>>(t+9))&1 == int(t==12), ("edge example",t))
        if t>=59 and t%7==3:
            m=(t-3)//7
            check([(x>>(t+i))&1 for i in range(4*m-4,t+1)]==outside(m), m)
    for m in range(8,12):
        for left in product((0,1),repeat=3):
            a=list(left)+outside(m)+[(7*m+3)%2]*14
            for _ in range(7):
                a=step(a)
            check(a==outside(m+1), (m,left))
    print("edge transitions: 32/32")


if __name__ == "__main__":
    fixed_checks()
    report_checks()
    checks_73()
    edges()
    print("OK: recorded data and finite tests only")
