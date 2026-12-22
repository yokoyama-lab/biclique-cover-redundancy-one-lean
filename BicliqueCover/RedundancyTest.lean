import BicliqueCover.RedundancyCompute
import BicliqueCover.Upper

/-!
# `R(B)` の定義の検算（具体例）

`RedundancyOne.lean`（帰着のグラフ専用の証明）は使わず、`RedundancyCompute.lean` の一般補題と
`decide +kernel` だけで値を決める。期待値は、別に書いた計算プログラムの値と大月・平田 2015 の本文から取った。

* ドミノ 1 個（帰着の `B` で `n = 1`）: 路の数は `z c` で 2、他の辺で 1、`R = 1`。
* 孤立辺 `K_{1,1}`: 両端の星が一致し、長さ 0 の路 1 本。`R = 0`。
* 3 個の二部クリークが辺 `x_0 y_0` を共有するグラフ: `x_0 y_0` の路が 3 本、`R = 2`。
* 4×4 の反例（研究速報 図 1）: `x_2 y_4` だけ 2 本、他の 8 辺は 1 本、`R = 1`。

（原文 Fig. 2 の `R = 2` は区間に鎖 `K_2 < K_4` があり、このファイルの反鎖の橋渡しでは計算できない。）
-/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000

namespace BicliqueCover.RedundancyTest

open BicliqueCover BicliqueCover.Gm LT RT

/-! ### ドミノ 1 個（`G` = 頂点 1 個、弧なし） -/

def noArc (_ _ : Fin 1) : Prop := False

instance : DecidableRel noArc := fun _ _ => isFalse id

instance : DecidableRel (Edge noArc) := fun l r => by unfold Edge; infer_instance

/-- ドミノ 1 個の `K_s(B)`: `K_0, L_0` と星 6 個（どれも相異なる）。 -/
def ksDomino : Finset (Pair (Fin 1 × LT) (Fin 1 × RT)) :=
  {bicK 0, bicL 0, ({(0, .a)}, {(0, .b), (0, .c)}), ({(0, .d)}, {(0, .e), (0, .c)}),
    ({(0, .z)}, {(0, .b), (0, .e), (0, .c)}), ({(0, .a), (0, .z)}, {(0, .b)}),
    ({(0, .z), (0, .d)}, {(0, .e)}), ({(0, .a), (0, .z), (0, .d)}, {(0, .c)})}

theorem domino_ks : ∀ K, InKs (Edge noArc) K ↔ K ∈ ksDomino := by decide +kernel

theorem domino_ok : AntichainOK (Edge noArc) ksDomino := by decide +kernel

theorem domino_table (x : Fin 1 × LT) (y : Fin 1 × RT) :
    pathCount (Edge noArc) x y =
      if Edge noArc x y then (if x.2 = .z ∧ y.2 = .c then 2 else 1) else 0 := by
  rw [pathCount_eq_pcOf domino_ks domino_ok]
  revert x y
  decide +kernel

theorem domino_R : R (Edge noArc) = 1 := by
  rw [R_eq_Rcomp domino_ks domino_ok]
  decide +kernel

/-! ### 孤立辺 `K_{1,1}` -/

def E11 (_ _ : Fin 1) : Prop := True

instance : DecidableRel E11 := fun _ _ => isTrue trivial

def ks11 : Finset (Pair (Fin 1) (Fin 1)) := {({0}, {0})}

theorem k11_ks : ∀ K, InKs E11 K ↔ K ∈ ks11 := by decide +kernel

theorem k11_ok : AntichainOK E11 ks11 := by decide +kernel

theorem k11_count : pathCount E11 0 0 = 1 := by
  rw [pathCount_eq_pcOf k11_ks k11_ok]
  decide +kernel

theorem k11_R : R E11 = 0 := by
  rw [R_eq_Rcomp k11_ks k11_ok]
  decide +kernel

/-! ### 辺 `x_0 y_0` を 3 個の二部クリーク `({x_0, x_k}, {y_0, y_k})` が共有するグラフ（`R = 2`） -/

def Etri (i j : Fin 4) : Prop := i = 0 ∨ j = 0 ∨ i = j

instance : DecidableRel Etri := fun i j => by unfold Etri; infer_instance

def ksTri : Finset (Pair (Fin 4) (Fin 4)) :=
  {({0}, {0, 1, 2, 3}), ({0, 1}, {0, 1}), ({0, 1}, {1}), ({0, 1, 2, 3}, {0}),
    ({0, 2}, {0, 2}), ({0, 2}, {2}), ({0, 3}, {0, 3}), ({0, 3}, {3}),
    ({1}, {0, 1}), ({2}, {0, 2}), ({3}, {0, 3})}

theorem tri_ks : ∀ K, InKs Etri K ↔ K ∈ ksTri := by decide +kernel

theorem tri_ok : AntichainOK Etri ksTri := by decide +kernel

def tblTri : Fin 4 → Fin 4 → ℕ := ![![3, 1, 1, 1], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]

theorem tri_table (x y : Fin 4) : pathCount Etri x y = tblTri x y := by
  rw [pathCount_eq_pcOf tri_ks tri_ok]
  revert x y
  decide +kernel

theorem tri_R : R Etri = 2 := by
  rw [R_eq_Rcomp tri_ks tri_ok]
  decide +kernel

/-! ### 解説ページ 4.1 節の 4×4 の反例（`x_2 y_4` だけ路が 2 本、`R = 1`） -/

def Mkyo : Fin 4 → Fin 4 → Bool :=
  ![![false, true, true, true], ![true, false, true, true], ![true, false, false, true],
    ![false, false, true, false]]

def Ekyo (i j : Fin 4) : Prop := Mkyo i j = true

instance : DecidableRel Ekyo := fun i j => by unfold Ekyo; infer_instance

def ksKyo : Finset (Pair (Fin 4) (Fin 4)) :=
  {({0}, {1}), ({0}, {1, 2, 3}), ({0, 1}, {2, 3}), ({0, 1, 2}, {3}), ({0, 1, 3}, {2}),
    ({1}, {0, 2, 3}), ({1, 2}, {0}), ({1, 2}, {0, 3}), ({2}, {0, 3}), ({3}, {2})}

theorem kyo_ks : ∀ K, InKs Ekyo K ↔ K ∈ ksKyo := by decide +kernel

theorem kyo_ok : AntichainOK Ekyo ksKyo := by decide +kernel

def tblKyo : Fin 4 → Fin 4 → ℕ := ![![0, 1, 1, 1], ![1, 0, 1, 2], ![1, 0, 0, 1], ![0, 0, 1, 0]]

theorem kyo_table (x y : Fin 4) : pathCount Ekyo x y = tblKyo x y := by
  rw [pathCount_eq_pcOf kyo_ks kyo_ok]
  revert x y
  decide +kernel

theorem kyo_R : R Ekyo = 1 := by
  rw [R_eq_Rcomp kyo_ks kyo_ok]
  decide +kernel

end BicliqueCover.RedundancyTest
