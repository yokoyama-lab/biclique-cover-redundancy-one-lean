# biclique-cover-redundancy-one-lean

Lean 4 (Mathlib) proofs accompanying the letter

> T. Yokoyama and H. Otsuki, "NP-hardness of minimum biclique edge cover on bipartite graphs with redundant parameter one" (in Japanese).

横山哲郎，大月英明「路重複数が1の二部グラフにおける最小二部クリーク辺被覆のNP困難性」の主張を，Lean 4 と Mathlib で証明したものである．

## 論文の主張と Lean の定理

定理はどれも名前空間 `BicliqueCover` の中にある．

| 論文 | Lean の定理 | ファイル |
|---|---|---|
| 定理1の前半（$R(B)=1$，最小被覆 3，最小カット 4） | `Letter.theorem1_counterexample` | `Section3.lean` |
| 定理1の後半（連結グラフで差が非有界） | `Unbounded.gap_unbounded_connected` | `Unbounded.lean` |
| Thm. 4 の反例，要素を極大に限った場合 | `Theorem4Test.kyo_not_cut`，`Letter.kyo_not_cut_maximal` | `Cuts.lean`，`Section3.lean` |
| ドミノ自体が Thm. 4 の文言の反例 | `Letter.edom_iso`，`Letter.domino_not_cut` | `Section3.lean` |
| 補題1の等式 $\tau(G)=\tau(G_0)+\|E(G_0)\|$ | `Subdiv.subdiv_vcNumber` | `Subdivision.lean` |
| 補題2の前半（長さ8以下の閉路） | `Letter.short_cycle_one_domino` | `Section4.lean` |
| 補題2の後半（両側2頂点以上の二部クリーク） | `big_biclique_in_domino` | `Structure.lean` |
| 補題3（路数と $R(B)=1$） | `pathCount_domino`，`R_eq_one` | `RedundancyOne.lean` |
| 補題4（最小被覆の要素数） | `coverNumber_eq` | `Main.lean` |
| 定理2の帰着の正しさ，$R(B)=1$，大きさ | `LetterNP.reduce_correct`，`LetterNP.reduce_R`，`LetterNP.bOf_size` | `Hardness.lean` |
| 定理2（下の仮定のもとで） | `LetterNP.np_hard_R_one` | `Hardness.lean` |
| 系1（長さ6と8の誘導閉路なし） | `Letter.subdiv_no_induced_C6_C8`，`LetterNP.np_hard_cor1` | `Section4.lean`，`Hardness.lean` |
| 系1の後の注意（反例 $B$ を誘導部分グラフに含む） | `Letter.containsKyo_of_in_out` | `Section4.lean` |

路重複数 $R(B)$ の定義は `Redundancy.lean` にある．大月と平田（IEICE Trans. Inf. & Syst., vol.E98-D, no.3, pp.497-502, 2015）の定義に従う．

## 証明していないこと

- **NP困難性そのもの．** `np_hard_R_one` と `np_hard_cor1` は，次の3つを仮定に置く．「NP困難性が多項式時間の帰着で引き継がれること」，「頂点被覆問題がNP困難であること」，「帰着の写像が多項式時間で計算できること」．「多項式時間」と「NP困難」は抽象的な述語であり，計算モデルは定義していない．仮定なしに証明したのは，帰着の正しさ，$R(B)=1$，構成されるグラフの大きさの式である．
- **補題1の「閉路の長さは9以上」．** 長さ3と4の閉路がないことと，補題2の前半を直接証明している．
- **全数検査による主張．** 8頂点以下と15頂点以下の二部グラフの全数検査は，計算機プログラムによるもので，ここには含まれない．
- 定理1の最小被覆は，$\mathcal K_s(B)$ の要素からなる被覆の最小の要素数として定義している．どの二部クリークも $\mathcal K_s(B)$ の要素に広げられるので，論文の定義と同じ値になるが，この一般の対応は証明していない．

## 検査のしかた

```bash
lake exe cache get
lake build
```

`BicliqueCover/Axioms.lean` が，上の表の定理が使う公理をビルドのログに出力する．使う公理は `propext`，`Classical.choice`，`Quot.sound` だけである．`sorry`，`native_decide`，独自の `axiom` は使っていない．

## 生成AIの利用

証明の作成には生成AI（Anthropic 社の Claude Code）の支援を受けた．内容の責任は著者が負う．

## ライセンス

Copyright 2026 Tetsuo Yokoyama. [Apache License 2.0](LICENSE) で公開する．
