import BicliqueCover.Subdivision
import BicliqueCover.Restriction
import BicliqueCover.Section4

/-!
# 研究速報 定理 2: `R(B) = 1` に制限した最小二部クリーク辺被覆の NP 困難性

Mathlib には多項式時間の多対一帰着と NP 困難性の枠組みが無い（`Mathlib.Computability` にあるのは
`TM2ComputableInPolyTime`（多項式時間で計算できる関数）と、計算可能関数による多対一帰着
`ManyOneReducible` まで）。帰着の構成が多項式時間であることを機械モデルで示すのも現実的でない。
そこで次の形で述べる。

1. **無条件に示すもの**:
   * 帰着の正しさ `reduce_correct`: `G0` が大きさ `k` 以下の頂点被覆をもつ ⇔ 構成した `B` が
     `2|V(G)| + k + |E(G0)|` 個以下の二部クリークで全辺を被覆できる（`G` は `G0` の細分）。
   * `reduce_R`: 構成した `B` は `R(B) = 1`。
   * 構成の大きさ `bOf_size`: `B` の左右の頂点数はそれぞれ `3(|V(G0)| + 2|E(G0)|)`、
     しきい値は `2(|V(G0)| + 2|E(G0)|) + k + |E(G0)|`、`|E(G0)| ≤ |V(G0)|²`。
2. **仮定に置くもの**（`Framework` と定理の引数。`axiom` にはしない）:
   * `Framework.PolyTime`, `Framework.NPHard`: 抽象的な述語。
   * `Framework.reduce`: NP 困難性は多項式時間の多対一帰着で引き継がれる（NP 困難性の定義から従う一般的事実）。
   * `hVC`: 頂点被覆問題は NP 困難（Karp 1972, NODE COVER）。
   * `hpoly`: 帰着の写像 `reduceR1` は多項式時間で計算できる（論文の構成の主張。Lean では大きさの上界
     `bOf_size` を示すだけで、計算モデル上の時間は示さない）。
3. **結論** `np_hard_R_one`: `R(B) = 1` の二部グラフに制限した最小二部クリーク辺被覆の判定問題は NP 困難。

系 1 の形 `np_hard_cor1`: `R(B) = 1` かつ長さ 6, 8 の誘導閉路を含まないクラスに制限しても NP 困難
（同じ形の仮定。`bOf_cycleFree` は `Section4.subdiv_no_induced_C6_C8` を同型で運ぶ）。

`np_hard_R_one_consistent` で、仮定をすべて満たす（自明な）モデルが存在すること（仮定が矛盾しないこと）を
確かめる。

注意: 帰着の写像は `Fintype.equivFin` を通す `noncomputable` な定義で、辺は `Prop` 値の関係として持つ。
したがって `hpoly` は Lean の計算としての意味をもたない抽象的な仮定である。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace LetterNP

open Subdiv Gm

/-! ## 問題（インスタンスと言語） -/

/-- 頂点被覆問題のインスタンス: 頂点 `Fin n` の単純グラフ `G` としきい値 `k`。 -/
structure VCInst where
  n : ℕ
  G : SimpleGraph (Fin n)
  k : ℕ

/-- 頂点被覆問題（Karp 1972 の NODE COVER）: 大きさ `k` 以下の頂点被覆がある。 -/
def VC (x : VCInst) : Prop :=
  ∃ S : Finset (Fin x.n), S.card ≤ x.k ∧ ∀ i j, x.G.Adj i j → i ∈ S ∨ j ∈ S

/-- 二部グラフの二部クリーク辺被覆のインスタンス: 左 `Fin p`、右 `Fin q`、辺 `E`、しきい値 `k`。 -/
structure BCInst where
  p : ℕ
  q : ℕ
  E : Fin p → Fin q → Prop
  k : ℕ

/-- `k` 個以下の二部クリーク（左右とも空でない `A × D ⊆ E`）で全辺を被覆できる。 -/
def HasCoverLE {α β : Type*} (E : α → β → Prop) (k : ℕ) : Prop :=
  ∃ F : Finset (Finset α × Finset β), F.card ≤ k ∧
    (∀ K ∈ F, K.1.Nonempty ∧ K.2.Nonempty ∧ ∀ a ∈ K.1, ∀ b ∈ K.2, E a b) ∧
    ∀ a b, E a b → ∃ K ∈ F, a ∈ K.1 ∧ b ∈ K.2

/-- 最小二部クリーク辺被覆の判定問題。 -/
def BC (x : BCInst) : Prop := HasCoverLE x.E x.k

/-- インスタンスの `R(B)`（大月・平田 2015 の式 (1)(2)。`Gm.R`）。 -/
noncomputable def Rof (x : BCInst) : ℕ := by classical exact Gm.R x.E

/-- `R(B) = 1` のインスタンス。 -/
abbrev BCR1 := {x : BCInst // Rof x = 1}

/-- **`R(B) = 1` に制限した**最小二部クリーク辺被覆の判定問題。 -/
def BCRestricted (x : BCR1) : Prop := BC x.1

/-! ## `HasCoverLE` は同型で不変 -/

section Iso

variable {α β α' β' : Type*} [DecidableEq α'] [DecidableEq β']

lemma hasCoverLE_of_equiv (eα : α ≃ α') (eβ : β ≃ β') (E' : α' → β' → Prop) {k : ℕ}
    (h : HasCoverLE (fun a b => E' (eα a) (eβ b)) k) : HasCoverLE E' k := by
  obtain ⟨F, hcard, hbic, hcov⟩ := h
  let φ : Finset α × Finset β → Finset α' × Finset β' :=
    fun K => (K.1.map eα.toEmbedding, K.2.map eβ.toEmbedding)
  refine ⟨F.image φ, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro K hK
    obtain ⟨K0, hK0, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨h1, h2, h3⟩ := hbic K0 hK0
    refine ⟨h1.map, h2.map, ?_⟩
    intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hb'
    exact h3 a ha b hb
  · intro a b hab
    obtain ⟨K, hK, ha, hb⟩ := hcov (eα.symm a) (eβ.symm b) (by simpa using hab)
    refine ⟨φ K, Finset.mem_image_of_mem φ hK, ?_, ?_⟩
    · exact Finset.mem_map.2 ⟨_, ha, by simp⟩
    · exact Finset.mem_map.2 ⟨_, hb, by simp⟩

lemma hasCoverLE_equiv_iff [DecidableEq α] [DecidableEq β] (eα : α ≃ α') (eβ : β ≃ β')
    (E' : α' → β' → Prop) {k : ℕ} :
    HasCoverLE (fun a b => E' (eα a) (eβ b)) k ↔ HasCoverLE E' k := by
  refine ⟨hasCoverLE_of_equiv eα eβ E', fun h => ?_⟩
  apply hasCoverLE_of_equiv eα.symm eβ.symm
  simpa using h

end Iso

/-! ## 帰着の構成 -/

/-- 単純グラフ `G` の向き付け: `i < j` の向き。 -/
def orient {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : Prop := G.Adj i j ∧ i < j

lemma orient_oriented {n : ℕ} (G : SimpleGraph (Fin n)) : Oriented (orient G) :=
  ⟨fun i h => lt_irrefl i h.2, fun _ _ h h' => lt_asymm h.2 h'.2⟩

/-- 細分 `G` の頂点数 `N = |V(G0)| + 2|E(G0)|`。 -/
noncomputable abbrev Nof {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Subdiv.N (orient G)

/-- 左頂点 `Fin N × {a, d, z}` の番号付け。 -/
noncomputable def eL {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin (Nof G) × LT ≃ Fin (Fintype.card (Fin (Nof G) × LT)) :=
  Fintype.equivFin _

/-- 右頂点 `Fin N × {b, e, c}` の番号付け。 -/
noncomputable def eR {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin (Nof G) × RT ≃ Fin (Fintype.card (Fin (Nof G) × RT)) :=
  Fintype.equivFin _

/-- **帰着の構成**（研究速報 第 4 節）: `G0 = G` を細分し（`subdivArc`）、各頂点にドミノを置き、弧ごとに
辺 `a_i b_j` を加えた `B`。しきい値は `2|V(G)| + k + |E(G0)|`。 -/
noncomputable def bOf {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : BCInst where
  p := Fintype.card (Fin (Nof G) × LT)
  q := Fintype.card (Fin (Nof G) × RT)
  E := fun a b => Edge (subdivArc (orient G)) ((eL G).symm a) ((eR G).symm b)
  k := 2 * Nof G + k + numArcs (orient G)

/-- 頂点 1 個・辺なしのグラフ（`n = 0` の入力の行き先。ドミノ 1 個、しきい値 2）。 -/
def G1 : SimpleGraph (Fin 1) := ⊥

/-- 帰着の写像。`n = 0` の入力（常に YES）は、ドミノ 1 個の YES インスタンスに写す。 -/
noncomputable def reduce (x : VCInst) : BCInst :=
  if x.n = 0 then bOf G1 0 else bOf x.G x.k

/-! ## 帰着の正しさ（無条件） -/

lemma vc_iff_isVC {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∀ i j, G.Adj i j → i ∈ S ∨ j ∈ S) ↔ IsVC (orient G) S := by
  constructor
  · intro h i j hij
    exact h i j hij.1
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h i j ⟨hij, hlt⟩
    · exact (G.irrefl hij).elim
    · exact (h j i ⟨hij.symm, hgt⟩).symm

/-- `VC ⟨n, G, k⟩ ↔ τ(G) ≤ k`。 -/
lemma vc_iff_le {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) {t : ℕ}
    (ht : IsVCNumber (orient G) t) : VC ⟨n, G, k⟩ ↔ t ≤ k := by
  constructor
  · rintro ⟨S, hS, hcov⟩
    exact (ht.2 ⟨S, (vc_iff_isVC G S).1 hcov, rfl⟩).trans hS
  · intro hk
    obtain ⟨S, hS, hcard⟩ := ht.1
    exact ⟨S, hcard ▸ hk, (vc_iff_isVC G S).2 hS⟩

lemma hasCoverLE_iff_isCover {m : ℕ} (arc : Fin m → Fin m → Prop) (k : ℕ) :
    HasCoverLE (Edge arc) k ↔ ∃ F, IsCover arc F ∧ F.card ≤ k := by
  constructor
  · rintro ⟨F, hc, hb, hcov⟩
    exact ⟨F, ⟨hb, hcov⟩, hc⟩
  · rintro ⟨F, ⟨hb, hcov⟩, hc⟩
    exact ⟨F, hc, hb, hcov⟩

/-- **帰着の正しさ**（`n ≥ 1` の場合も `n = 0` の場合も含む一般形）:
`G` が大きさ `k` 以下の頂点被覆をもつ ⇔ `bOf G k` が YES。 -/
theorem bOf_correct {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    VC ⟨n, G, k⟩ ↔ BC (bOf G k) := by
  obtain ⟨t, ht⟩ := exists_vcNumber (arc := orient G)
  have hβ := subdiv_coverNumber (orient_oriented G) ht
  rw [vc_iff_le G k ht]
  change t ≤ k ↔ HasCoverLE (fun a b => Edge (subdivArc (orient G)) ((eL G).symm a)
    ((eR G).symm b)) (2 * Nof G + k + numArcs (orient G))
  rw [hasCoverLE_equiv_iff, hasCoverLE_iff_isCover]
  have hN : Nof G = N (orient G) := rfl
  constructor
  · intro hk
    obtain ⟨F, hF, hc⟩ := hβ.1
    exact ⟨F, hF, by omega⟩
  · rintro ⟨F, hF, hc⟩
    have := hβ.2 ⟨F, hF, rfl⟩
    omega

/-- **帰着の正しさ**: `VC x ↔ BC (reduce x)`。 -/
theorem reduce_correct (x : VCInst) : VC x ↔ BC (reduce x) := by
  unfold reduce
  split_ifs with h0
  · obtain ⟨n, G, k⟩ := x
    simp only at h0
    subst h0
    have hyes : VC ⟨0, G, k⟩ := ⟨∅, by simp, fun i => i.elim0⟩
    have hyes1 : VC ⟨1, G1, 0⟩ := ⟨∅, by simp, fun i j h => by simp [G1] at h⟩
    exact ⟨fun _ => (bOf_correct G1 0).1 hyes1, fun _ => hyes⟩
  · exact bOf_correct x.G x.k

/-- **`R(B) = 1`**（`G` が頂点を 1 個以上もつとき）。 -/
theorem bOf_R {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (k : ℕ) : Rof (bOf G k) = 1 := by
  classical
  have h1 : Gm.R (Edge (subdivArc (orient G))) = 1 := subdiv_R_eq_one (orient_oriented G) hn
  unfold Rof bOf
  simp only
  apply le_antisymm
  · rw [← h1]
    exact R_restrict _ (eL G).symm.toEmbedding (eR G).symm.toEmbedding
  · rw [← h1]
    have := R_restrict (fun a b => Edge (subdivArc (orient G)) ((eL G).symm a) ((eR G).symm b))
      (eL G).toEmbedding (eR G).toEmbedding
    simpa using this

theorem reduce_R (x : VCInst) : Rof (reduce x) = 1 := by
  unfold reduce
  split_ifs with h0
  · exact bOf_R Nat.one_pos G1 0
  · exact bOf_R (Nat.pos_of_ne_zero h0) x.G x.k

/-- 帰着の写像（値は `R = 1` のインスタンス）。 -/
noncomputable def reduceR1 (x : VCInst) : BCR1 := ⟨reduce x, reduce_R x⟩

/-! ## 構成の大きさ（多項式の上界） -/

open Classical in
/-- `|E(G0)|`（`i < j` で隣接する組の数）は向き付けの弧の本数に等しい。 -/
theorem numArcs_orient {n : ℕ} (G : SimpleGraph (Fin n)) :
    numArcs (orient G) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  rw [numArcs, Fintype.card_subtype]
  congr 1
  ext p
  simp [orient, and_comm]

/-- **構成の大きさ。** `m = |E(G0)|` として、`B` の左右の頂点数はそれぞれ `3(n + 2m)`、しきい値は
`2(n + 2m) + k + m`、`m ≤ n²`。辺の数は左右の頂点数の積以下なので、すべて `n, k` の多項式で抑えられる。 -/
theorem bOf_size {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (bOf G k).p = 3 * (n + 2 * numArcs (orient G)) ∧
      (bOf G k).q = 3 * (n + 2 * numArcs (orient G)) ∧
      (bOf G k).k = 2 * (n + 2 * numArcs (orient G)) + k + numArcs (orient G) ∧
      numArcs (orient G) ≤ n * n := by
  classical
  have hN : Nof G = n + 2 * numArcs (orient G) := subdiv_card
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bOf, Fintype.card_prod, Fintype.card_fin, hN]
    rw [show Fintype.card LT = 3 from rfl]; ring
  · simp only [bOf, Fintype.card_prod, Fintype.card_fin, hN]
    rw [show Fintype.card RT = 3 from rfl]; ring
  · simp only [bOf, hN]
  · rw [numArcs, Fintype.card_subtype]
    calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = n * n := by simp

/-! ## NP 困難性（抽象的な枠組みのもとで） -/

/-- 計算量の抽象的な枠組み。`PolyTime f`（多項式時間で計算できる）と `NPHard A`（NP 困難）は抽象的な
述語で、満たすべき性質として「NP 困難性は多項式時間の多対一帰着で引き継がれる」だけを要求する。 -/
structure Framework where
  PolyTime : {α β : Type} → (α → β) → Prop
  NPHard : {α : Type} → (α → Prop) → Prop
  reduce : ∀ {α β : Type} (A : α → Prop) (B : β → Prop) (f : α → β),
    PolyTime f → (∀ x, A x ↔ B (f x)) → NPHard A → NPHard B

/-- **定理 2（NP 困難性）。** 頂点被覆問題が NP 困難（`hVC`、Karp 1972）で、帰着の写像が多項式時間
（`hpoly`）なら、`R(B) = 1` の二部グラフに制限した最小二部クリーク辺被覆の判定問題は NP 困難。 -/
theorem np_hard_R_one (fw : Framework) (hVC : fw.NPHard VC) (hpoly : fw.PolyTime reduceR1) :
    fw.NPHard BCRestricted :=
  fw.reduce VC BCRestricted reduceR1 hpoly (fun x => reduce_correct x) hVC

/-- 仮定が矛盾しないことの確認: 「多項式時間」を常に真、「NP 困難」を「YES のインスタンスがある」と
読む自明なモデルは `Framework` の性質と `hVC`, `hpoly` を満たす。 -/
theorem np_hard_R_one_consistent :
    ∃ fw : Framework, fw.NPHard VC ∧ fw.PolyTime reduceR1 := by
  refine ⟨⟨fun _ => True, fun A => ∃ x, A x, ?_⟩, ⟨⟨0, ⊥, 0⟩, ∅, by simp, fun i => i.elim0⟩,
    trivial⟩
  rintro α β A B f - hAB ⟨x, hx⟩
  exact ⟨f x, (hAB x).1 hx⟩

/-! ## 系 1 の形: `R(B) = 1` かつ長さ 6, 8 の誘導閉路を含まないクラスに制限しても NP 困難 -/

/-- `R(B) = 1` で、長さ 6 と 8 の誘導閉路を左右どちら向きでも含まない。 -/
def R1CycleFree (x : BCInst) : Prop :=
  Rof x = 1 ∧ ¬ ContainsEither Letter.C6 x.E ∧ ¬ ContainsEither Letter.C8 x.E

abbrev BCR1C := {x : BCInst // R1CycleFree x}

/-- 系 1 のクラスに制限した判定問題。 -/
def BCRestrictedC (x : BCR1C) : Prop := BC x.1

theorem bOf_cycleFree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ¬ ContainsEither Letter.C6 (bOf G k).E ∧ ¬ ContainsEither Letter.C8 (bOf G k).E := by
  have h := Letter.subdiv_no_induced_C6_C8 (orient_oriented G)
  exact ⟨fun hc => h.1 (ContainsEither.of_restrict (eL G).symm.toEmbedding
      (eR G).symm.toEmbedding hc),
    fun hc => h.2 (ContainsEither.of_restrict (eL G).symm.toEmbedding
      (eR G).symm.toEmbedding hc)⟩

theorem reduce_R1CycleFree (x : VCInst) : R1CycleFree (reduce x) := by
  refine ⟨reduce_R x, ?_⟩
  by_cases h0 : x.n = 0
  · have : reduce x = bOf G1 0 := if_pos h0
    rw [this]; exact bOf_cycleFree G1 0
  · have : reduce x = bOf x.G x.k := if_neg h0
    rw [this]; exact bOf_cycleFree x.G x.k

/-- 帰着の写像（値は系 1 のクラスのインスタンス）。 -/
noncomputable def reduceR1C (x : VCInst) : BCR1C := ⟨reduce x, reduce_R1CycleFree x⟩

/-- **系 1（NP 困難性の形）。** 仮定は `np_hard_R_one` と同じ形（写像だけ `reduceR1C`）。 -/
theorem np_hard_cor1 (fw : Framework) (hVC : fw.NPHard VC) (hpoly : fw.PolyTime reduceR1C) :
    fw.NPHard BCRestrictedC :=
  fw.reduce VC BCRestrictedC reduceR1C hpoly (fun x => reduce_correct x) hVC

end LetterNP

end BicliqueCover
