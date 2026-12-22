import Mathlib

/-!
# 二部クリーク辺被覆の帰着（研究速報 定理 2）の定義

頂点 `Fin n` の有限グラフ `G` を向き付け `arc` で与える（`G` の辺 ⇔ `arc i j ∨ arc j i`）。
各頂点 `i` にドミノ（左 a_i, d_i, z_i / 右 b_i, e_i, c_i）を置き、
弧 `i → j` ごとに辺 `a_i b_j` を足した二部グラフを `Edge arc` とする。
-/

namespace BicliqueCover

/-- 左側の 3 種（Python 検査の順序 a,d,z）。 -/
inductive LT
  | a | d | z
  deriving DecidableEq, Fintype, Repr

/-- 右側の 3 種（Python 検査の順序 b,e,c）。 -/
inductive RT
  | b | e | c
  deriving DecidableEq, Fintype, Repr

open LT RT

/-- ドミノ内の辺: a b, a c, z b, z c, z e, d e, d c。 -/
def dom : LT → RT → Bool
  | .a, .b => true
  | .a, .c => true
  | .z, .b => true
  | .z, .c => true
  | .z, .e => true
  | .d, .e => true
  | .d, .c => true
  | _, _ => false

variable {n : ℕ} (arc : Fin n → Fin n → Prop)

/-- 二部グラフ `B` の辺。ドミノ内の辺と、弧 `i → j` ごとの `a_i b_j`。 -/
def Edge (l : Fin n × LT) (r : Fin n × RT) : Prop :=
  (l.1 = r.1 ∧ dom l.2 r.2 = true) ∨ (l.2 = .a ∧ r.2 = .b ∧ arc l.1 r.1)

/-- 左右の頂点集合の組。 -/
abbrev Bic (n : ℕ) := Finset (Fin n × LT) × Finset (Fin n × RT)

/-- 二部クリーク: 左右とも空でなく `A × D ⊆ E`。 -/
def IsBiclique (X : Bic n) : Prop :=
  X.1.Nonempty ∧ X.2.Nonempty ∧ ∀ l ∈ X.1, ∀ r ∈ X.2, Edge arc l r

/-- 辺被覆: 二部クリークの有限族で、全辺を含む。 -/
def IsCover (F : Finset (Bic n)) : Prop :=
  (∀ X ∈ F, IsBiclique arc X) ∧ ∀ l r, Edge arc l r → ∃ X ∈ F, l ∈ X.1 ∧ r ∈ X.2

/-- `G` の頂点被覆。 -/
def IsVC (S : Finset (Fin n)) : Prop := ∀ i j, arc i j → i ∈ S ∨ j ∈ S

/-- `G` の隣接（向きを忘れたもの）。 -/
def Adj (i j : Fin n) : Prop := arc i j ∨ arc j i

/-- 向き付け: 各辺にちょうど一方向の弧（ループなし・逆向きの重複なし）。 -/
structure Oriented : Prop where
  irrefl : ∀ i, ¬ arc i i
  asymm : ∀ i j, arc i j → ¬ arc j i

/-- `G` は長さ 3 の閉路を持たない。 -/
def NoTriangle : Prop :=
  ∀ i j k, Adj arc i j → Adj arc j k → Adj arc k i → False

/-- `G` は長さ 4 の閉路を持たない（i, j, k, m は i ≠ k, j ≠ m、隣接から残りも相異なる）。 -/
def NoSquare : Prop :=
  ∀ i j k m, Adj arc i j → Adj arc j k → Adj arc k m → Adj arc m i → i ≠ k → j ≠ m → False

/-- 最小頂点被覆の大きさが `t`。 -/
def IsVCNumber (t : ℕ) : Prop := IsLeast {k | ∃ S, IsVC arc S ∧ S.card = k} t

/-- 最小辺被覆数（二部クリーク数）が `β`。 -/
def IsCoverNumber (β : ℕ) : Prop := IsLeast {k | ∃ F, IsCover arc F ∧ F.card = k} β

end BicliqueCover
