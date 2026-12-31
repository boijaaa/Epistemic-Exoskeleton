# 再現手順

Linux、Python 3.10 以降の標準ライブラリ、Bash、g++（C++17、OpenMP）、diff を使う。Python の最適化オプションと C++ の NDEBUG は使わない。ルートから実行する。

```sh
bash check.sh
```

組数復元の有限検査、実軌道4例、3段後の合流、7段と9段の最短性、次の1段に要る情報、壁の位相、全223証明書の再検査を行う。検査に先立って同梱された実軌道の出現語を作り直す場合は extras.sh を先に実行する。

## 追加検査

次のコマンドは独立に実行できる。大きい全列挙や長い実軌道の再計算を含む。

```sh
bash extras.sh
bash wall/run.sh
d=$(mktemp -d)
g++ -O3 -std=c++17 carry/scalar.cpp -o "$d/scalar"
"$d/scalar" | diff -u carry/real.txt -
g++ -O3 -std=c++17 -march=native annulus/horizon.cpp -o "$d/horizon"
"$d/horizon" 6400000 | diff -u annulus/horizon.csv -
python3 -B annulus/packet.py | diff -u annulus/results.txt -
```

- carry は組数復元と1例での機械の同定。scalar.cpp は時計を1個ずつ更新して、ビット並列版と照合する。
- local は時計語の全出現集合、連続する履歴への制約、局所保存則の検査。next_bit はこのうち中心の全出現語を使う。
- annulus は距離条件の証明と全規則への適用、wall は規則73で小さいずらし幅を除外する検査。
- heights と moving は時間周期3の帯を仮定した場合の、隣り合う組の同期時刻と内側の境目に対する補足。extras.sh で local と併せて照合する。

資料は [Epistemic-Exoskeleton](https://github.com/boijaaa/Epistemic-Exoskeleton) の v0.12、v0.13 に基づく。各議論で引用した既存結果を使用する。外部リポジトリへの変更は行わない。
