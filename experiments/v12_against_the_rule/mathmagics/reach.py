"""部屋の中の時計を1つだけ変えると、その違いは壁まで届くか。Python 3.10 以上の標準ライブラリだけ。

    python -B reach.py > results/reach.csv      1分ほど

黒1マスから始めた規則73を、時計の列(../clocks/)で動かす。右半分だけを持ち、真ん中で折り返すので、
左右の同じ場所を同時に変えることになる。段 t0 に、真ん中と壁のあいだの、真ん中に近い半分の時計を
1つずつ選び、次に鳴るまでの段数を、ほかの2通りに変える。変えないものと並べて動かし、違いが壁の先頭の
すぐ内側(offset -2 か -1)まで届くか、途中で全部消えるかを見る。

並びは、大きな整数2つで持つ。now のビット i が1なら時計 i はいま鳴っている。two なら、あと2段で鳴る。
"""
import sys

LIMIT = 30                                      # t0 の何倍の段まで待つか

def step(now, two, n, t):
    full = (1 << n) - 1
    left, right = (now << 1 | now >> 1 & 1) & full, now >> 1 | (t % 2 == 0) << n - 1
    return full & ~(now | two), now & (left ^ right)

def start(t0):
    """段 t0 の、変えていない並び"""
    n = t0 // 2 + 40
    now, two = (1 << n) - 2, 0                  # 段0では、真ん中の時計だけが次の段に鳴る。ほかは全部鳴る
    for t in range(t0):
        now, two = step(now, two, n, t)
    return now, two, n

def grow(now, two, n, extra, t):
    """外側へ広げる。光の届いていない時計は、偶数段に鳴る"""
    if t % 2 == 0:
        now |= ((1 << extra) - 1) << n
    return now, two, n + extra

def follow(base, t0, clock, change):
    """違いが壁に届いた段を返す。消えたら、消えた段をマイナスにして返す。どちらでもなければ None"""
    now, two, n = base
    wait = 0 if now >> clock & 1 else 2 if two >> clock & 1 else 1
    wait = (wait + change) % 3
    now2, two2 = now & ~(1 << clock) | (wait == 0) << clock, two & ~(1 << clock) | (wait == 2) << clock
    for t in range(t0, LIMIT * t0):
        if n < t // 2 + 20:
            now2, two2, _ = grow(now2, two2, n, 512, t)
            now, two, n = grow(now, two, n, 512, t)
        now, two = step(now, two, n, t)
        now2, two2 = step(now2, two2, n, t)
        differ = (now ^ now2) | (two ^ two2)
        if not differ:
            return -(t + 1)
        if (t + 1) % 7 == 3:
            begin = 2 * ((t + 1) // 7) - 1      # 壁の始まり(offset 0)の時計
            assert differ >> begin == 0         # 壁とその外側は変わらない
            if differ >> begin - 2:
                return t + 1
    return None

def trial(t0):
    base = start(t0)
    begin = 2 * (t0 // 7) - 1
    return [follow(base, t0, clock, change) for clock in range(1, begin // 2 + 1) for change in (1, 2)]

def row(t0):
    assert t0 % 7 == 3
    results = trial(t0)
    reached = sorted(x for x in results if x is not None and x > 0)
    gone = [-x for x in results if x is not None and x < 0]
    return [t0, len(results), len(reached), len(gone), results.count(None), reached[0], reached[len(reached) // 2], reached[-1]]

if __name__ == "__main__":
    print("step,changes,reached,vanished,undecided,first,middle,last")
    for t0 in map(int, sys.argv[1:] or (248, 500, 1004, 2005, 4000)):
        print(*row(t0), sep=",", flush=True)
