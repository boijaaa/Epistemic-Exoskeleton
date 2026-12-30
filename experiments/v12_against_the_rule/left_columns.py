"""規則 30 の、左端から j 列目の斜めの列が、何段ごとのくり返しに落ち着くかを測る。

左の列 j は、段 t の、左端(マス -t)から右へ j マス目の色。左端は 0 列目。
    L_j(t+1) = L_{j-2}(t) xor (L_{j-1}(t) or L_j(t))
なので、左の列は、それより左の列だけで決まる。始めの J 列を 1 つの整数のビットで持って進める。

J 列がそろって 32 段前と同じになったら、その先はずっと同じことのくり返しになる(J 列だけで次が決まるため)。
だから、ここで出す列の番号は、見た範囲だけの話ではなく、この先ずっと正しい。

    python left_columns.py           測って results/left_columns.csv に書く
    python left_columns.py --check   測り直して、保存済みの表と、README の表と比べる

64 段の行は、ここでは測らない。left_columns_64.c が「2,107,985,255 列目より手前では 64 段にならない」ことを調べ、
ちょうどその列で 64 段になることは Cappallo(2026)による。

Python 3.12、標準ライブラリだけ。数秒。
"""

import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = HERE / "results" / "left_columns.csv"
J, T = 88_000, 240_000
FIRST_64 = 2_107_985_255


def settled():
    """落ち着いたあとの 32 段ぶん。"""
    mask = (1 << J) - 1
    v = 1
    for _ in range(T):
        v = (v << 2 ^ (v << 1 | v)) & mask
    rows = []
    for _ in range(33):
        rows.append(v)
        v = (v << 2 ^ (v << 1 | v)) & mask
    assert rows[32] == rows[0], "まだ落ち着いていない"
    return rows[:32]


def table():
    rows = settled()
    out = []
    for k in range(5):
        P = 1 << k
        differ = 0
        for t in range(32):
            differ |= rows[t] ^ rows[(t + P) % 32]
        j = (differ & -differ).bit_length() - 1      # P 段ごとにはくり返さない、いちばん左の列
        out.append({"period": 2 * P, "first_column": j, "column_per_period": f"{j / (2 * P):.1f}", "source": "left_columns.py"})
    out.append({"period": 64, "first_column": FIRST_64, "column_per_period": f"{FIRST_64 / 64:.1f}",
                "source": "left_columns_64.c (lower bound), Cappallo 2026 (exact)"})
    return out


def main():
    rows = table()
    for r in rows:
        print(f"{r['period']:3d} 段　{r['first_column']:,} 列目　列÷段数 {float(r['column_per_period']):,.1f}")
    if "--check" in sys.argv:
        saved = list(csv.DictReader(TABLE.open()))
        same = saved == [{k: str(v) for k, v in r.items()} for r in rows]
        readme = (HERE / "README.md").read_text(encoding="utf-8")
        shown = all(f"| {r['period']}段 | {r['first_column']:,} |" in readme for r in rows)
        print("保存済みの表と一致" if same else "保存済みの表と一致しない")
        print("README の表と一致" if shown else "README の表と一致しない")
        sys.exit(0 if same and shown else 1)
    TABLE.parent.mkdir(exist_ok=True)
    with TABLE.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
