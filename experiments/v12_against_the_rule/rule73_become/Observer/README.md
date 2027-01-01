# 規則73　観測方法の再帰と中心の識別

[本編](Rule73-Observer.md) の第1、2節が中心の色に必要な観測長の証明、第5節が XOR を時間発展そのものとする場合の障害である。時刻0は原点だけが黒で、外は無限の白とする。ここでの検査は数式の有限部分や計算機援用の主張を確かめるもの。無限時刻についての帰納法は各文書を参照されたい。

| 文書 | 役割 |
|---|---|
| [spacing.md](spacing.md)、[linear.md](linear.md) | 全位置における比較間隔と XOR 観測の分類 |
| [correspondence.md](correspondence.md) | 3値時計、可逆性と有限範囲の曖昧さ |
| [selfscale.md](selfscale.md) | 規則73への整数倍率の縮小を排除 |
| [seed_local.md](seed_local.md)、[seed_finite.md](seed_finite.md) | 出力規則を変えたときの検査と帰納法 |
| [Wall.md](Wall.md) | 足す型が始まる時刻と間隔の制約 |
| [Annihilator.md](Annihilator.md) | 足す型を、繰り返し差を取って判定する必要十分条件 |

## 短い検査

Python 3.10以上。検査を無効にする最適化オプションは使わない。以下は展開したフォルダ内で実行する。各プログラムと同名の .log に記録例がある。observer と marker には後述のデータを渡した場合の出力も含めてある。

~~~bash
for name in correspondence edges spacing linear selfscale seed_local seed_finite annihilator observer marker
do
  python3 "$name.py" || exit 1
done
~~~

白黒から独立に2組の時刻を再現するには、GCC の C++17 を使う。

~~~bash
g++ -O3 -march=native -std=c++17 direct.cpp -o direct
./direct
~~~

## 大きいデータでの再現

64ビットのリトルエンディアン環境、GNU C++17、OpenMP、NumPy を使う。wall.cpp は128ビット整数を使う。生成するバイナリ2個の合計は448,112,000バイトで、ZIPには含まない。出力名は固定なので、他の作業ファイルのない展開先で実行する。生成済みの記録を再利用するときは下記ハッシュを確認する。計算時間の大半は2つの記録の生成にかかる。

~~~bash
export OMP_NUM_THREADS=4
for name in clocks seed
do
  g++ -O3 -march=native -std=c++17 -fopenmp "$name.cpp" -o "$name" || exit 1
done
./clocks 12000000
./seed 5501750
sha256sum -c binary.sha256
python3 observer.py center.bin
python3 center_ambiguity.py center.bin
python3 validate.py
python3 marker.py wall512.bin
g++ -O3 -std=c++17 wall.cpp -o wall
./wall wall512.bin 8 7
~~~

最後の2行は `total n 8 survivors 0` と `total n 7 survivors 0` になる。候補の延べ数は `awk '/^ n 7 / {a+=$10} END{print a}' wall.log` で確認できる。同じ標本対を別の位相・長さで数えることがある。重複を除いた設定数ではない。

## 記録の由来と限界

clocks.cpp は前回の Neti、seed.cpp と validate.py は前回の Aion で使った生成・照合コード。今回その出力を再利用した。center.bin は奇数時刻ごとに0時計と2時計の位置をそれぞれ64ビットで収録する。wall512.bin は標本番号0始まりで、壁の内側から順に512ビットずつ収録する。時間の更新は、両方とも3値時計の規則を用いる。直接の白黒計算と照合した範囲は本編と Wall.md に記載した。今回の結果には、全時刻の衝突幅が非有界だとする証明は含まれない。

同梱ファイルは `sha256sum -c MANIFEST.sha256` で確認できる。
