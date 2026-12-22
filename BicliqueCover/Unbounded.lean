import BicliqueCover.Cuts

/-!
# 研究速報の定理 1「最小カットと最小被覆の差は `R(B) = 1` で非有界」

構成（研究速報の定理 1 の証明）: 4×4 の反例 `B₀`（`RedundancyTest.Ekyo`）の複製を `t` 個並べ、
各複製の `y_3`（0 始まりで添字 2）を新しい左頂点 `z` に結ぶ。このグラフ `Et t` について、任意の `t ≥ 1` で

* `R(Et t) = 1`（`R_eq_one`）、
* `K_s` の要素（どれも二部クリーク）`3t` 個以下からなる被覆がある（`coverF`・`card_coverF`・`coverF_covers`・
  `coverF_inKs`・`coverF_isBiclique`。各複製の `X_1, K, Y_3`）、
* カットはどれも `4t` 個以上（`card_cut_ge`。頂点を共有しない `4t` 本の路があるため）で、ちょうど `4t` 個のカット
  （右の星の全体 `cutY`）がある、
* `Et t` は連結（`gr_connected`）。

まとめは `main`、差の非有界性は `gap_unbounded`・`gap_unbounded_connected`。研究速報の定理 1 の前半
（`B₀` で最小被覆 3、最小カット 4）はここでは扱わない。

`R = 1` の証明は `RedundancyOne.lean` と同じ筋: 路の内点は両側 2 頂点以上の極大二部クリーク（`Gm.mid_el`）で、
それは各複製の `K_i, L_i` に限る（`big_eq`）。同じ辺を含むものは比較不能なので路は長さ 2 以下になり、
路の数は「辺の指示関数 + 中心辺 `x_2 y_4` の指示関数」になる（`pathCount_eq`）。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Unbounded

open Gm RedundancyTest

/-- 左頂点: `t` 個の複製の `x_1, …, x_4`（`.inl (i, a)`）と新しい頂点 `z`（`.inr ()`）。 -/
abbrev LV (t : ℕ) := Fin t × Fin 4 ⊕ Unit

/-- 右頂点: `t` 個の複製の `y_1, …, y_4`。 -/
abbrev RV (t : ℕ) := Fin t × Fin 4

/-- 辺: 同じ複製の中では `B₀` の辺、`z` は各複製の `y_3`（添字 2）と隣接。 -/
def Et (t : ℕ) : LV t → RV t → Prop
  | .inl p, q => p.1 = q.1 ∧ Mkyo p.2 q.2 = true
  | .inr _, q => q.2 = 2

instance (t : ℕ) : DecidableRel (Et t)
  | .inl p, q => inferInstanceAs (Decidable (p.1 = q.1 ∧ Mkyo p.2 q.2 = true))
  | .inr _, q => inferInstanceAs (Decidable (q.2 = 2))

variable {t : ℕ}

@[simp] lemma et_inl {i j : Fin t} {a b : Fin 4} :
    Et t (.inl (i, a)) (j, b) ↔ i = j ∧ Mkyo a b = true := Iff.rfl

@[simp] lemma et_inr {u : Unit} {j : Fin t} {b : Fin 4} : Et t (.inr u) (j, b) ↔ b = 2 := Iff.rfl

/-! ## 複製 `i` への埋め込み -/

/-- `B₀` の組 `P` を複製 `i` に写したもの。 -/
def emb (i : Fin t) (P : Finset (Fin 4) × Finset (Fin 4)) : Pair (LV t) (RV t) :=
  (P.1.image fun a => (.inl (i, a) : LV t), P.2.image fun b => ((i, b) : RV t))

lemma inl_injective (i : Fin t) : Function.Injective fun a : Fin 4 => (.inl (i, a) : LV t) :=
  fun a b h => by simpa using h

lemma pair_injective (i : Fin t) : Function.Injective fun b : Fin 4 => ((i, b) : RV t) :=
  fun a b h => by simpa using h

lemma emb_injective (i : Fin t) : Function.Injective (emb (t := t) i) := by
  intro P Q h
  simp only [emb, Prod.mk.injEq] at h
  exact Prod.ext (Finset.image_injective (inl_injective i) h.1)
    (Finset.image_injective (pair_injective i) h.2)

lemma card_emb_fst (i : Fin t) (P : Finset (Fin 4) × Finset (Fin 4)) :
    (emb i P).1.card = P.1.card := Finset.card_image_of_injective _ (inl_injective i)

lemma card_emb_snd (i : Fin t) (P : Finset (Fin 4) × Finset (Fin 4)) :
    (emb i P).2.card = P.2.card := Finset.card_image_of_injective _ (pair_injective i)

lemma emb_isBiclique (i : Fin t) {P : Finset (Fin 4) × Finset (Fin 4)} (hP : Gm.IsBiclique Ekyo P) :
    Gm.IsBiclique (Et t) (emb i P) := by
  obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, hPE⟩ := hP
  refine ⟨⟨.inl (i, a0), Finset.mem_image_of_mem _ ha0⟩,
    ⟨(i, b0), Finset.mem_image_of_mem _ hb0⟩, ?_⟩
  intro x hx y hy
  simp only [emb, Finset.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨rfl, hPE a ha b hb⟩

/-- 組の複製 `i` の部分を `B₀` に引き戻したもの。 -/
def restr (i : Fin t) (K : Pair (LV t) (RV t)) : Pair (Fin 4) (Fin 4) :=
  (Finset.univ.filter fun a => (.inl (i, a) : LV t) ∈ K.1,
    Finset.univ.filter fun b => ((i, b) : RV t) ∈ K.2)

@[simp] lemma mem_restr_fst {i : Fin t} {K : Pair (LV t) (RV t)} {a : Fin 4} :
    a ∈ (restr i K).1 ↔ (.inl (i, a) : LV t) ∈ K.1 := by simp [restr]

@[simp] lemma mem_restr_snd {i : Fin t} {K : Pair (LV t) (RV t)} {b : Fin 4} :
    b ∈ (restr i K).2 ↔ ((i, b) : RV t) ∈ K.2 := by simp [restr]

/-- 複製 `i` の中にある組は、`B₀` の組の像。 -/
lemma eq_emb_of_sub {K : Pair (LV t) (RV t)} (i : Fin t) (hx : ∀ x ∈ K.1, ∃ a, x = .inl (i, a))
    (hy : ∀ y ∈ K.2, ∃ b, y = (i, b)) : K = emb i (restr i K) := by
  refine Prod.ext ?_ ?_
  · ext x
    simp only [emb, Finset.mem_image, mem_restr_fst]
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := hx x h
      exact ⟨a, h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  · ext y
    simp only [emb, Finset.mem_image, mem_restr_snd]
    constructor
    · intro h
      obtain ⟨b, rfl⟩ := hy y h
      exact ⟨b, h, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb

/-- 複製 `i` の中にある二部クリークは、`B₀` の二部クリークの像。 -/
lemma restr_isBiclique {K : Pair (LV t) (RV t)} (i : Fin t) (hK : Gm.IsBiclique (Et t) K)
    (hx : ∀ x ∈ K.1, ∃ a, x = .inl (i, a)) (hy : ∀ y ∈ K.2, ∃ b, y = (i, b)) :
    Gm.IsBiclique Ekyo (restr i K) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx'⟩ := hK.1
    obtain ⟨a, rfl⟩ := hx x hx'
    exact ⟨a, mem_restr_fst.2 hx'⟩
  · obtain ⟨y, hy'⟩ := hK.2.1
    obtain ⟨b, rfl⟩ := hy y hy'
    exact ⟨b, mem_restr_snd.2 hy'⟩
  · intro a ha b hb
    have := hK.2.2 _ (mem_restr_fst.1 ha) _ (mem_restr_snd.1 hb)
    simpa [Ekyo] using this

/-- `B₀` の極大二部クリークで、右側が `{y_3}` でないものは、複製でも極大。 -/
lemma emb_isMaximal (i : Fin t) {P : Finset (Fin 4) × Finset (Fin 4)} (hP : IsMaximal Ekyo P)
    (hz : ∃ b ∈ P.2, b ≠ 2) : IsMaximal (Et t) (emb i P) := by
  refine ⟨emb_isBiclique i hP.1, fun K' hK' h1 h2 => ?_⟩
  obtain ⟨a0, ha0⟩ := hP.1.1
  obtain ⟨bz, hbz, hbz2⟩ := hz
  have hx : ∀ x ∈ K'.1, ∃ a, x = .inl (i, a) := by
    intro x hx
    have := hK'.2.2 x hx (i, bz) (h2 (Finset.mem_image_of_mem _ hbz))
    rcases x with ⟨j, a⟩ | u
    · simp only [et_inl] at this
      exact ⟨a, by rw [this.1]⟩
    · simp only [et_inr] at this
      exact absurd this hbz2
  have hy : ∀ y ∈ K'.2, ∃ b, y = (i, b) := by
    intro y hy
    have := hK'.2.2 _ (h1 (Finset.mem_image_of_mem _ ha0)) y hy
    obtain ⟨j, b⟩ := y
    simp only [et_inl] at this
    exact ⟨b, by rw [this.1]⟩
  have hE := eq_emb_of_sub i hx hy
  have s1 : P.1 ⊆ (restr i K').1 := fun a ha => mem_restr_fst.2 (h1 (Finset.mem_image_of_mem _ ha))
  have s2 : P.2 ⊆ (restr i K').2 := fun b hb => mem_restr_snd.2 (h2 (Finset.mem_image_of_mem _ hb))
  rw [hE, hP.2 _ (restr_isBiclique i hK' hx hy) s1 s2]

/-! ## 両側 2 頂点以上の極大二部クリークは `K_i` と `L_i` だけ -/

/-- 複製 `i` の `K = ({x_2, x_3}, {y_1, y_4})`。 -/
def Kc (i : Fin t) : Pair (LV t) (RV t) := emb i ({1, 2}, {0, 3})

/-- 複製 `i` の `L = ({x_1, x_2}, {y_3, y_4})`。 -/
def Lc (i : Fin t) : Pair (LV t) (RV t) := emb i ({0, 1}, {2, 3})

lemma kyo_K_max : IsMaximal Ekyo (({1, 2}, {0, 3}) : Finset (Fin 4) × Finset (Fin 4)) := by
  decide +kernel

lemma kyo_L_max : IsMaximal Ekyo (({0, 1}, {2, 3}) : Finset (Fin 4) × Finset (Fin 4)) := by
  decide +kernel

/-- `B₀` の両側 2 頂点以上の極大二部クリークは `K` と `L` だけ（有限の検査）。 -/
lemma kyo_big_set : (Finset.univ.filter fun P : Pair (Fin 4) (Fin 4) =>
    IsMaximal Ekyo P ∧ 2 ≤ P.1.card ∧ 2 ≤ P.2.card) = {({1, 2}, {0, 3}), ({0, 1}, {2, 3})} := by
  decide +kernel

lemma kyo_big (P : Pair (Fin 4) (Fin 4)) (hP : IsMaximal Ekyo P) (h1 : 2 ≤ P.1.card)
    (h2 : 2 ≤ P.2.card) : P = ({1, 2}, {0, 3}) ∨ P = ({0, 1}, {2, 3}) := by
  have : P ∈ (Finset.univ.filter fun P : Pair (Fin 4) (Fin 4) =>
      IsMaximal Ekyo P ∧ 2 ≤ P.1.card ∧ 2 ≤ P.2.card) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hP, h1, h2⟩
  rw [kyo_big_set] at this
  simpa using this

lemma Kc_isMaximal (i : Fin t) : IsMaximal (Et t) (Kc i) :=
  emb_isMaximal i kyo_K_max ⟨0, by decide, by decide⟩

lemma Lc_isMaximal (i : Fin t) : IsMaximal (Et t) (Lc i) :=
  emb_isMaximal i kyo_L_max ⟨3, by decide, by decide⟩

/-- **両側 2 頂点以上の極大二部クリークは、ある複製の `K_i` か `L_i`。** -/
lemma big_eq {K : Pair (LV t) (RV t)} (hK : IsMaximal (Et t) K) (h1 : 2 ≤ K.1.card)
    (h2 : 2 ≤ K.2.card) : ∃ i, K = Kc i ∨ K = Lc i := by
  -- `z` は入らない（`z` の近傍は各複製の `y_3` で、2 個の共通の隣は `z` だけ）
  have hz : ∀ u : Unit, (.inr u : LV t) ∉ K.1 := by
    intro u hu
    obtain ⟨y, hy, y', hy', hne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two h2)
    obtain ⟨x, hx, x', hx', hxne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two h1)
    have : ∃ w ∈ K.1, w ≠ .inr u := by
      by_cases h : x = .inr u
      · exact ⟨x', hx', fun h' => hxne (h.trans h'.symm)⟩
      · exact ⟨x, hx, h⟩
    obtain ⟨w, hw, hwne⟩ := this
    have ey := hK.1.2.2 _ hu y hy
    have ey' := hK.1.2.2 _ hu y' hy'
    rcases w with ⟨k, a⟩ | u'
    · have e1 := hK.1.2.2 _ hw y hy
      have e2 := hK.1.2.2 _ hw y' hy'
      obtain ⟨j, b⟩ := y
      obtain ⟨j', b'⟩ := y'
      simp only [et_inl, et_inr] at e1 e2 ey ey'
      apply hne
      rw [← e1.1, ← e2.1, ey, ey']
    · exact hwne (by cases u; cases u'; rfl)
  obtain ⟨x0, hx0⟩ := hK.1.1
  rcases x0 with ⟨i, a0⟩ | u
  · have hy : ∀ y ∈ K.2, ∃ b, y = (i, b) := by
      intro y hy
      have := hK.1.2.2 _ hx0 y hy
      obtain ⟨j, b⟩ := y
      simp only [et_inl] at this
      exact ⟨b, by rw [this.1]⟩
    have hx : ∀ x ∈ K.1, ∃ a, x = .inl (i, a) := by
      intro x hx
      obtain ⟨y0, hy0⟩ := hK.1.2.1
      obtain ⟨b0, rfl⟩ := hy y0 hy0
      have e := hK.1.2.2 x hx _ hy0
      rcases x with ⟨j, a⟩ | u
      · simp only [et_inl] at e
        exact ⟨a, by rw [e.1]⟩
      · exact absurd hx (hz u)
    set P := restr i K with hPdef
    have hKP : K = emb i P := eq_emb_of_sub i hx hy
    have hPbic : Gm.IsBiclique Ekyo P := restr_isBiclique i hK.1 hx hy
    have hPmax : IsMaximal Ekyo P := by
      refine ⟨hPbic, fun P' hP' s1 s2 => ?_⟩
      have hsub1 : K.1 ⊆ (emb i P').1 := by
        intro x hxK
        obtain ⟨a, rfl⟩ := hx x hxK
        exact Finset.mem_image_of_mem _ (s1 (mem_restr_fst.2 hxK))
      have hsub2 : K.2 ⊆ (emb i P').2 := by
        intro y hyK
        obtain ⟨b, rfl⟩ := hy y hyK
        exact Finset.mem_image_of_mem _ (s2 (mem_restr_snd.2 hyK))
      have := hK.2 _ (emb_isBiclique i hP') hsub1 hsub2
      rw [hKP] at this
      exact emb_injective i this
    have c1 : 2 ≤ P.1.card := by rw [hKP, card_emb_fst] at h1; exact h1
    have c2 : 2 ≤ P.2.card := by rw [hKP, card_emb_snd] at h2; exact h2
    rcases kyo_big P hPmax c1 c2 with h | h
    · exact ⟨i, Or.inl (by rw [hKP, h]; rfl)⟩
    · exact ⟨i, Or.inr (by rw [hKP, h]; rfl)⟩
  · exact absurd hx0 (hz u)

/-! ## 所属の簡約 -/

@[simp] lemma inl_mem_emb {i j : Fin t} {a : Fin 4} {P : Pair (Fin 4) (Fin 4)} :
    (.inl (j, a) : LV t) ∈ (emb i P).1 ↔ j = i ∧ a ∈ P.1 := by
  simp only [emb, Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', rfl, rfl⟩
    exact ⟨rfl, ha'⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨a, ha, rfl, rfl⟩

@[simp] lemma inr_not_mem_emb {i : Fin t} {u : Unit} {P : Pair (Fin 4) (Fin 4)} :
    (.inr u : LV t) ∉ (emb i P).1 := by
  simp [emb]

@[simp] lemma pair_mem_emb {i j : Fin t} {b : Fin 4} {P : Pair (Fin 4) (Fin 4)} :
    ((j, b) : RV t) ∈ (emb i P).2 ↔ j = i ∧ b ∈ P.2 := by
  simp only [emb, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', rfl, rfl⟩
    exact ⟨rfl, hb'⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨b, hb, rfl, rfl⟩

lemma copy_eq {x : LV t} {i j : Fin t} {P Q : Pair (Fin 4) (Fin 4)} (h1 : x ∈ (emb i P).1)
    (h2 : x ∈ (emb j Q).1) : i = j := by
  rcases x with ⟨k, a⟩ | u
  · rw [inl_mem_emb] at h1 h2
    exact h1.1.symm.trans h2.1
  · exact absurd h1 inr_not_mem_emb

lemma card_Kc_fst (i : Fin t) : (Kc i).1.card = 2 := by rw [Kc, card_emb_fst]; rfl
lemma card_Kc_snd (i : Fin t) : (Kc i).2.card = 2 := by rw [Kc, card_emb_snd]; rfl
lemma card_Lc_fst (i : Fin t) : (Lc i).1.card = 2 := by rw [Lc, card_emb_fst]; rfl
lemma card_Lc_snd (i : Fin t) : (Lc i).2.card = 2 := by rw [Lc, card_emb_snd]; rfl

lemma ne_starX_of_card {K : Pair (LV t) (RV t)} (h : K.1.card = 2) (x : LV t) :
    K ≠ starX (Et t) x := by
  rintro rfl
  simp [starX] at h

lemma ne_starY_of_card {K : Pair (LV t) (RV t)} (h : K.2.card = 2) (y : RV t) :
    K ≠ starY (Et t) y := by
  rintro rfl
  simp [starY] at h

/-! ## 路の内点 -/

/-- 辺 `xy` の路の内点は、`x, y` を含む `K_i` か `L_i`。 -/
lemma mid_iff {x : LV t} {y : RV t} (hxy : Et t x y) (m : Node (LV t) (RV t)) :
    Mid (E := Et t) x y m ↔ ∃ i, (m = .el (Kc i) ∧ x ∈ (Kc i).1 ∧ y ∈ (Kc i).2) ∨
      (m = .el (Lc i) ∧ x ∈ (Lc i).1 ∧ y ∈ (Lc i).2) := by
  constructor
  · intro hm
    obtain ⟨K, rfl, hK, hx, hy, h1, h2⟩ := mid_el hxy hm
    obtain ⟨i, rfl | rfl⟩ := big_eq hK h1 h2
    · exact ⟨i, Or.inl ⟨rfl, hx, hy⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, hx, hy⟩⟩
  · rintro ⟨i, ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩⟩
    · exact mid_of_maximal (Kc_isMaximal i) hx hy (ne_starX_of_card (card_Kc_fst i) _)
        (ne_starY_of_card (card_Kc_snd i) _)
    · exact mid_of_maximal (Lc_isMaximal i) hx hy (ne_starX_of_card (card_Lc_fst i) _)
        (ne_starY_of_card (card_Lc_snd i) _)

lemma Lc_not_lt_Kc (i : Fin t) : ¬ Lt (.el (Lc i) : Node (LV t) (RV t)) (.el (Kc i)) := by
  rintro ⟨-, h2, -⟩
  have := h2 (pair_mem_emb.2 ⟨rfl, by decide⟩ : ((i, 2) : RV t) ∈ (Lc i).2)
  rw [Kc, pair_mem_emb] at this
  exact absurd this.2 (by decide)

lemma Kc_not_lt_Lc (i : Fin t) : ¬ Lt (.el (Kc i) : Node (LV t) (RV t)) (.el (Lc i)) := by
  rintro ⟨-, h2, -⟩
  have := h2 (pair_mem_emb.2 ⟨rfl, by decide⟩ : ((i, 0) : RV t) ∈ (Kc i).2)
  rw [Lc, pair_mem_emb] at this
  exact absurd this.2 (by decide)

/-- 同じ辺の内点どうしは比較不能。 -/
lemma mid_antichain {x : LV t} {y : RV t} (hxy : Et t x y) :
    ∀ m₁ m₂, Mid (E := Et t) x y m₁ → Mid (E := Et t) x y m₂ → ¬ Down m₁ m₂ := by
  intro m₁ m₂ h1 h2 hd
  rw [mid_iff hxy] at h1 h2
  obtain ⟨i, ⟨rfl, hx1, -⟩ | ⟨rfl, hx1, -⟩⟩ := h1 <;>
    obtain ⟨j, ⟨rfl, hx2, -⟩ | ⟨rfl, hx2, -⟩⟩ := h2 <;>
    · have hij : i = j := copy_eq hx1 hx2
      subst hij
      first
        | exact down_irrefl _ hd
        | exact Lc_not_lt_Kc i hd
        | exact Kc_not_lt_Lc i hd

/-- 中心辺 `x_2 y_4`（0 始まりで `(1, 3)`）の条件。 -/
lemma both_iff {x : LV t} {y : RV t} {i : Fin t} :
    ((x ∈ (Kc i).1 ∧ y ∈ (Kc i).2) ∧ (x ∈ (Lc i).1 ∧ y ∈ (Lc i).2)) ↔
      (x = .inl (i, 1) ∧ y = (i, 3)) := by
  have ha : ∀ a : Fin 4, (a ∈ ({1, 2} : Finset (Fin 4)) ∧ a ∈ ({0, 1} : Finset (Fin 4))) ↔ a = 1 := by
    decide
  have hb : ∀ b : Fin 4, (b ∈ ({0, 3} : Finset (Fin 4)) ∧ b ∈ ({2, 3} : Finset (Fin 4))) ↔ b = 3 := by
    decide
  obtain ⟨k, b⟩ := y
  rcases x with ⟨j, a⟩ | u
  · simp only [Kc, Lc, inl_mem_emb, pair_mem_emb, Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨rfl, a1⟩, ⟨rfl, b1⟩⟩, ⟨⟨-, a2⟩, ⟨-, b2⟩⟩⟩
      exact ⟨⟨rfl, (ha a).1 ⟨a1, a2⟩⟩, rfl, (hb b).1 ⟨b1, b2⟩⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩, ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩⟩
  · simp [Kc]

/-- 星どうしは一致しない（孤立辺がない）。 -/
lemma starX_ne_starY (x : LV t) (y : RV t) : starX (Et t) x ≠ starY (Et t) y := by
  intro h
  have h1 : ∀ x', Et t x' y → x' = x := by
    intro x' hx'
    have : x' ∈ (starY (Et t) y).1 := mem_starY_fst.2 hx'
    rw [← h] at this
    exact mem_starX_fst.1 this
  have h2 : ∀ y', Et t x y' → y' = y := by
    intro y' hy'
    have : y' ∈ (starX (Et t) x).2 := mem_starX_snd.2 hy'
    rw [h] at this
    exact mem_starY_snd.1 this
  obtain ⟨i, b⟩ := y
  have e : ∀ a b : Fin 4, Mkyo a b = true → Et t (.inl (i, a)) (i, b) := fun a b h => ⟨rfl, h⟩
  have two : ∀ a a' : Fin 4, a ≠ a' → Mkyo a b = true → Mkyo a' b = true → False := by
    intro a a' hne ha ha'
    have := (h1 _ (e a b ha)).trans (h1 _ (e a' b ha')).symm
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
    exact hne this
  fin_cases b
  · exact two 1 2 (by decide) (by decide) (by decide)
  · have hx := h1 _ (e 0 1 (by decide))
    subst hx
    have := h2 (i, 2) (e 0 2 (by decide))
    simp at this
  · exact two 0 1 (by decide) (by decide) (by decide)
  · exact two 0 1 (by decide) (by decide) (by decide)

/-! ## 路の数の表と `R = 1` -/

/-- 中心辺: `x = x_2`、`y = y_4`（同じ複製）。 -/
def IsC (x : LV t) (y : RV t) : Prop := x = .inl (y.1, 1) ∧ y.2 = 3

instance (x : LV t) (y : RV t) : Decidable (IsC x y) := by unfold IsC; infer_instance

lemma isC_iff {x : LV t} {y : RV t} : IsC x y ↔ ∃ i, x = .inl (i, 1) ∧ y = (i, 3) := by
  obtain ⟨k, b⟩ := y
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨k, rfl, rfl⟩
  · rintro ⟨i, rfl, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

lemma edge_of_isC {x : LV t} {y : RV t} (h : IsC x y) : Et t x y := by
  obtain ⟨i, rfl, rfl⟩ := isC_iff.1 h
  exact ⟨rfl, (by decide : Mkyo 1 3 = true)⟩

/-- **路の数の表。** 非辺で 0、中心辺 `x_2 y_4` で 2、他の辺で 1。 -/
theorem pathCount_eq (x : LV t) (y : RV t) :
    pathCount (Et t) x y = if Et t x y then (if IsC x y then 2 else 1) else 0 := by
  split_ifs with hxy hc
  · obtain ⟨i, hx, hy⟩ := isC_iff.1 hc
    have hb : (x ∈ (Kc i).1 ∧ y ∈ (Kc i).2) ∧ (x ∈ (Lc i).1 ∧ y ∈ (Lc i).2) :=
      both_iff.2 ⟨hx, hy⟩
    have hset : {m | Mid (E := Et t) x y m} = {.el (Kc i), .el (Lc i)} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mid_iff hxy]
      constructor
      · rintro ⟨j, ⟨h, hxj, -⟩ | ⟨h, hxj, -⟩⟩
        · have : j = i := copy_eq hxj hb.1.1
          subst this
          exact Or.inl h
        · have : j = i := copy_eq hxj hb.2.1
          subst this
          exact Or.inr h
      · rintro (h | h)
        · exact ⟨i, Or.inl ⟨h, hb.1⟩⟩
        · exact ⟨i, Or.inr ⟨h, hb.2⟩⟩
    rw [pathCount_of_antichain hxy (starX_ne_starY x y) (mid_antichain hxy)
      ⟨.el (Kc i), (mid_iff hxy _).2 ⟨i, Or.inl ⟨rfl, hb.1⟩⟩⟩, hset]
    apply Set.ncard_pair
    intro h
    have := congrArg (fun u : Node (LV t) (RV t) =>
      match u with | .el K => ((i, 2) : RV t) ∈ K.2 | _ => False) h
    simp only [Kc, Lc, pair_mem_emb, true_and] at this
    have h2 : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
    rw [← this] at h2
    exact absurd h2 (by decide)
  · by_cases hm : ∃ m, Mid (E := Et t) x y m
    · rw [pathCount_of_antichain hxy (starX_ne_starY x y) (mid_antichain hxy) hm]
      obtain ⟨m₀, hm₀⟩ := hm
      rw [Set.ncard_eq_one]
      refine ⟨m₀, Set.eq_singleton_iff_unique_mem.2 ⟨hm₀, fun m hm' => ?_⟩⟩
      obtain ⟨i, ⟨rfl, c1⟩ | ⟨rfl, c1⟩⟩ := (mid_iff hxy _).1 hm' <;>
        obtain ⟨j, ⟨rfl, c2⟩ | ⟨rfl, c2⟩⟩ := (mid_iff hxy _).1 hm₀ <;>
        · have hij : i = j := copy_eq c1.1 c2.1
          subst hij
          first
            | rfl
            | exact (hc (isC_iff.2 ⟨i, both_iff.1 ⟨c1, c2⟩⟩)).elim
            | exact (hc (isC_iff.2 ⟨i, both_iff.1 ⟨c2, c1⟩⟩)).elim
    · exact pathCount_of_no_mid hxy (starX_ne_starY x y) hm
  · rw [pathCount, paths_eq_empty hxy, Set.ncard_empty]

lemma paths_finite' (x : LV t) (y : RV t) : (paths (Et t) x y).Finite := by
  by_cases hxy : Et t x y
  · exact paths_finite_of_antichain hxy (starX_ne_starY x y) (mid_antichain hxy)
  · rw [paths_eq_empty hxy]; exact Set.finite_empty

lemma pathCount_split (x : LV t) (y : RV t) :
    pathCount (Et t) x y = (if Et t x y then 1 else 0) + (if IsC x y then 1 else 0) := by
  rw [pathCount_eq]
  by_cases hc : IsC x y
  · simp only [if_pos (edge_of_isC hc), if_pos hc]
  · simp only [if_neg hc]
    by_cases hxy : Et t x y <;> simp [hxy]

/-- `|P(x, ∗)| = d(x) + [x は x_2 型]`。 -/
theorem ncard_pathsFrom_eq (x : LV t) :
    (pathsFrom (Et t) x).ncard = degX (Et t) x + if ∃ i, x = .inl (i, 1) then 1 else 0 := by
  rw [ncard_pathsFrom x (paths_finite' x)]
  simp_rw [pathCount_split x]
  rw [Finset.sum_add_distrib, Finset.sum_boole, degX]
  congr 1
  by_cases hx : ∃ i, x = .inl (i, 1)
  · obtain ⟨i, rfl⟩ := hx
    rw [if_pos ⟨i, rfl⟩]
    have : ∀ y : RV t, IsC (.inl (i, 1)) y ↔ y = (i, 3) := by
      intro y
      rw [isC_iff]
      constructor
      · rintro ⟨j, h, rfl⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h
        rw [h]
      · rintro rfl
        exact ⟨i, rfl, rfl⟩
    simp_rw [this]
    simp
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun y _ => if_neg fun hc => hx ?_
    obtain ⟨i, h, -⟩ := isC_iff.1 hc
    exact ⟨i, h⟩

/-- `|P(∗, y)| = d(y) + [y は y_4 型]`。 -/
theorem ncard_pathsTo_eq (y : RV t) :
    (pathsTo (Et t) y).ncard = degY (Et t) y + if y.2 = 3 then 1 else 0 := by
  rw [ncard_pathsTo y (fun x => paths_finite' x y)]
  simp_rw [pathCount_split _ y]
  rw [Finset.sum_add_distrib, Finset.sum_boole, degY]
  congr 1
  by_cases hy : y.2 = 3
  · rw [if_pos hy]
    have : ∀ x : LV t, IsC x y ↔ x = .inl (y.1, 1) := fun x => ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    simp_rw [this]
    simp
  · rw [if_neg hy]
    exact Finset.sum_eq_zero fun x _ => if_neg fun hc => hy hc.2

theorem Rx_eq_one (ht : 0 < t) : Rx (Et t) = 1 := by
  have key : ∀ x : LV t, (pathsFrom (Et t) x).ncard - degX (Et t) x =
      if ∃ i, x = .inl (i, 1) then 1 else 0 := fun x => by
    rw [ncard_pathsFrom_eq]; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [key]; split_ifs <;> omega
  · refine le_trans ?_ (Finset.le_sup (f := fun x => (pathsFrom (Et t) x).ncard - degX (Et t) x)
      (Finset.mem_univ (.inl ((⟨0, ht⟩ : Fin t), 1))))
    rw [key, if_pos ⟨_, rfl⟩]

theorem Ry_eq_one (ht : 0 < t) : Ry (Et t) = 1 := by
  have key : ∀ y : RV t, (pathsTo (Et t) y).ncard - degY (Et t) y =
      if y.2 = 3 then 1 else 0 := fun y => by
    rw [ncard_pathsTo_eq]; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    rw [key]; split_ifs <;> omega
  · refine le_trans ?_ (Finset.le_sup (f := fun y => (pathsTo (Et t) y).ncard - degY (Et t) y)
      (Finset.mem_univ ((⟨0, ht⟩ : Fin t), (3 : Fin 4))))
    rw [key, if_pos rfl]

/-- **`R(Et t) = 1`**（`t ≥ 1`）。 -/
theorem R_eq_one (ht : 0 < t) : R (Et t) = 1 := by
  rw [R, Rx_eq_one ht, Ry_eq_one ht, max_self]

/-! ## 被覆 ≤ 3t -/

/-- 被覆: 各複製の `X_1`、`K`、`Y_3`（1 始まり。0 始まりでは `X_0`、`K_i`、`Y_2`）。 -/
def coverF (t : ℕ) : Finset (Pair (LV t) (RV t)) :=
  (Finset.univ.image fun i : Fin t => starX (Et t) (.inl (i, 0))) ∪
    (Finset.univ.image fun i : Fin t => Kc i) ∪
    (Finset.univ.image fun i : Fin t => starY (Et t) (i, 2))

lemma starX_mem_coverF (i : Fin t) : starX (Et t) (.inl (i, 0)) ∈ coverF t :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma Kc_mem_coverF (i : Fin t) : Kc i ∈ coverF t :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma starY_mem_coverF (i : Fin t) : starY (Et t) (i, 2) ∈ coverF t :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma card_coverF : (coverF t).card ≤ 3 * t := by
  have h : ∀ {γ : Type} [DecidableEq γ] (f : Fin t → γ), (Finset.univ.image f).card ≤ t :=
    fun f => Finset.card_image_le.trans (by simp)
  unfold coverF
  have := Finset.card_union_le
    ((Finset.univ.image fun i : Fin t => starX (Et t) (.inl (i, 0))) ∪
      (Finset.univ.image fun i : Fin t => Kc i))
    (Finset.univ.image fun i : Fin t => starY (Et t) (i, 2))
  have := Finset.card_union_le (Finset.univ.image fun i : Fin t => starX (Et t) (.inl (i, 0)))
    (Finset.univ.image fun i : Fin t => Kc i)
  have := h (fun i : Fin t => starX (Et t) (.inl (i, 0)))
  have := h (fun i : Fin t => Kc i)
  have := h (fun i : Fin t => starY (Et t) (i, 2))
  omega

lemma coverF_inKs : ∀ K ∈ coverF t, InKs (Et t) K := by
  intro K hK
  simp only [coverF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hK
  rcases hK with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inl (Kc_isMaximal i)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- 被覆の要素はどれも二部クリーク（`InKs` は孤立点の星も含むので、別に示す）。 -/
lemma coverF_isBiclique : ∀ K ∈ coverF t, Gm.IsBiclique (Et t) K := by
  intro K hK
  simp only [coverF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hK
  rcases hK with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact isBiclique_starX (show Et t (.inl (i, 0)) (i, 1) from ⟨rfl, (by decide : Mkyo 0 1 = true)⟩)
  · exact (Kc_isMaximal i).1
  · exact isBiclique_starY (show Et t (.inl (i, 0)) (i, 2) from ⟨rfl, (by decide : Mkyo 0 2 = true)⟩)

lemma kyo_cover_cases : ∀ a b : Fin 4, Mkyo a b = true →
    a = 0 ∨ b = 2 ∨ (a ∈ ({1, 2} : Finset (Fin 4)) ∧ b ∈ ({0, 3} : Finset (Fin 4))) := by
  decide

lemma coverF_covers : Covers (Et t) (coverF t) := by
  intro x y hxy
  obtain ⟨j, b⟩ := y
  rcases x with ⟨i, a⟩ | u
  · have hij : i = j := hxy.1
    have hab : Mkyo a b = true := hxy.2
    subst hij
    rcases kyo_cover_cases a b hab with rfl | rfl | ⟨ha, hb⟩
    · exact ⟨_, starX_mem_coverF i, mem_starX_fst.2 rfl, mem_starX_snd.2 hxy⟩
    · exact ⟨_, starY_mem_coverF i, mem_starY_fst.2 hxy, mem_starY_snd.2 rfl⟩
    · exact ⟨_, Kc_mem_coverF i, by rw [Kc, inl_mem_emb]; exact ⟨rfl, ha⟩,
        by rw [Kc, pair_mem_emb]; exact ⟨rfl, hb⟩⟩
  · have hb : b = 2 := hxy
    subst hb
    exact ⟨_, starY_mem_coverF j, mem_starY_fst.2 hxy, mem_starY_snd.2 rfl⟩

/-! ## カット ≥ 4t（とちょうど 4t のカットの存在） -/

lemma isPath_mem_end {N : Type*} {V : N → Prop} {A : N → N → Prop} :
    ∀ {l : List N} {s u : N}, IsPath V A l s u → u ∈ l
  | [], _, _, h => (h : False).elim
  | [_], _, _, h => by
      obtain ⟨-, rfl, -⟩ := h
      exact List.mem_singleton_self _
  | _ :: _ :: _, _, _, h => by
      obtain ⟨-, -, h⟩ := h
      exact List.mem_cons_of_mem _ (isPath_mem_end h)

/-- 路は終点の星 `Y_j` を通る。 -/
lemma starY_mem_of_paths {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {E : α → β → Prop} [DecidableRel E] {x : α} {y : β} {l : List (Node α β)}
    (hl : l ∈ paths E x y) : Node.el (starY E y) ∈ l := by
  simp only [paths, Set.mem_setOf_eq] at hl
  exact isPath_mem_end hl

lemma starY_injective : Function.Injective (starY (Et t)) := fun y y' h => by
  have : y ∈ (starY (Et t) y').2 := by rw [← h]; exact mem_starY_snd.2 rfl
  exact mem_starY_snd.1 this

/-- 右側の星の全体はカット（大きさ `4t`）。下界 `4t` が空虚でないことの証人。 -/
def cutY (t : ℕ) : Finset (Pair (LV t) (RV t)) := Finset.univ.image (starY (Et t))

lemma cutY_isCut : IsCut (Et t) (cutY t) := by
  refine ⟨fun K hK => ?_, fun x y l hl =>
    ⟨starY (Et t) y, Finset.mem_image_of_mem _ (Finset.mem_univ y), starY_mem_of_paths hl⟩⟩
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hK
  exact Or.inr (Or.inr ⟨y, rfl⟩)

lemma card_cutY : (cutY t).card = 4 * t := by
  rw [cutY, Finset.card_image_of_injective _ starY_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- 各複製の 4 本の路（0 始まり）: `x_0→y_1`、`x_1→L→y_3`、`x_2→K→y_0`、`x_3→y_2`。 -/
def pth (i : Fin t) : Fin 4 → List (Node (LV t) (RV t)) :=
  ![[.el (starX (Et t) (.inl (i, 0))), .el (starY (Et t) (i, 1))],
    [.el (starX (Et t) (.inl (i, 1))), .el (Lc i), .el (starY (Et t) (i, 3))],
    [.el (starX (Et t) (.inl (i, 2))), .el (Kc i), .el (starY (Et t) (i, 0))],
    [.el (starX (Et t) (.inl (i, 3))), .el (starY (Et t) (i, 2))]]

lemma pth0 (i : Fin t) :
    [.el (starX (Et t) (.inl (i, 0))), .el (starY (Et t) (i, 1))] ∈
      paths (Et t) (.inl (i, 0)) (i, 1) := by
  have hxy : Et t (.inl (i, 0)) (i, 1) := ⟨rfl, (by decide : Mkyo 0 1 = true)⟩
  rw [paths_eq_of_antichain hxy (starX_ne_starY _ _) (mid_antichain hxy)]
  refine Or.inl ⟨rfl, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨j, ⟨-, h1, -⟩ | ⟨-, -, h2⟩⟩ := (mid_iff hxy m).1 hm
  · rw [Kc, inl_mem_emb] at h1
    exact absurd h1.2 (by decide)
  · rw [Lc, pair_mem_emb] at h2
    exact absurd h2.2 (by decide)

lemma pth1 (i : Fin t) :
    [.el (starX (Et t) (.inl (i, 1))), .el (Lc i), .el (starY (Et t) (i, 3))] ∈
      paths (Et t) (.inl (i, 1)) (i, 3) := by
  have hxy : Et t (.inl (i, 1)) (i, 3) := ⟨rfl, (by decide : Mkyo 1 3 = true)⟩
  rw [paths_eq_of_antichain hxy (starX_ne_starY _ _) (mid_antichain hxy)]
  refine Or.inr ⟨_, (mid_iff hxy _).2 ⟨i, Or.inr ⟨rfl, ?_, ?_⟩⟩, rfl⟩
  · rw [Lc, inl_mem_emb]; exact ⟨rfl, by decide⟩
  · rw [Lc, pair_mem_emb]; exact ⟨rfl, by decide⟩

lemma pth2 (i : Fin t) :
    [.el (starX (Et t) (.inl (i, 2))), .el (Kc i), .el (starY (Et t) (i, 0))] ∈
      paths (Et t) (.inl (i, 2)) (i, 0) := by
  have hxy : Et t (.inl (i, 2)) (i, 0) := ⟨rfl, (by decide : Mkyo 2 0 = true)⟩
  rw [paths_eq_of_antichain hxy (starX_ne_starY _ _) (mid_antichain hxy)]
  refine Or.inr ⟨_, (mid_iff hxy _).2 ⟨i, Or.inl ⟨rfl, ?_, ?_⟩⟩, rfl⟩
  · rw [Kc, inl_mem_emb]; exact ⟨rfl, by decide⟩
  · rw [Kc, pair_mem_emb]; exact ⟨rfl, by decide⟩

lemma pth3 (i : Fin t) :
    [.el (starX (Et t) (.inl (i, 3))), .el (starY (Et t) (i, 2))] ∈
      paths (Et t) (.inl (i, 3)) (i, 2) := by
  have hxy : Et t (.inl (i, 3)) (i, 2) := ⟨rfl, (by decide : Mkyo 3 2 = true)⟩
  rw [paths_eq_of_antichain hxy (starX_ne_starY _ _) (mid_antichain hxy)]
  refine Or.inl ⟨rfl, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨j, ⟨-, h1, -⟩ | ⟨-, h1, -⟩⟩ := (mid_iff hxy m).1 hm
  · rw [Kc, inl_mem_emb] at h1
    exact absurd h1.2 (by decide)
  · rw [Lc, inl_mem_emb] at h1
    exact absurd h1.2 (by decide)

lemma pth_mem (i : Fin t) (r : Fin 4) : ∃ x y, pth i r ∈ paths (Et t) x y := by
  fin_cases r
  · exact ⟨_, _, pth0 i⟩
  · exact ⟨_, _, pth1 i⟩
  · exact ⟨_, _, pth2 i⟩
  · exact ⟨_, _, pth3 i⟩

/-- 要素 `K` の右側が属する複製の集合と、右側の頂点の型の集合。 -/
def cp (K : Pair (LV t) (RV t)) : Finset (Fin t) := K.2.image Prod.fst
def sgn (K : Pair (LV t) (RV t)) : Finset (Fin 4) := K.2.image Prod.snd

/-- 右側の型の集合から、どの路の要素かを読む表。 -/
def code (S : Finset (Fin 4)) : Fin 4 :=
  if 1 ∈ S then 0 else if 2 ∈ S ∧ 3 ∉ S then 3 else if 0 ∈ S ∧ 2 ∉ S then 2 else 1

lemma read_off {K : Pair (LV t) (RV t)} {i : Fin t} {S : Finset (Fin 4)} {r : Fin 4}
    (h : K.2 = S.image fun b => ((i, b) : RV t)) (hS : S.Nonempty) (hc : code S = r) :
    cp K = {i} ∧ code (sgn K) = r := by
  refine ⟨?_, ?_⟩
  · rw [cp, h, Finset.image_image]
    exact Finset.image_const hS i
  · rw [sgn, h, Finset.image_image]
    simpa using hc

lemma starX_snd (i : Fin t) (a : Fin 4) :
    (starX (Et t) (.inl (i, a))).2 =
      (Finset.univ.filter fun b => Mkyo a b = true).image fun b => ((i, b) : RV t) := by
  ext ⟨j, b⟩
  simp only [starX, Finset.mem_filter, Finset.mem_univ, true_and, et_inl, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨b, h, rfl, rfl⟩
  · rintro ⟨b', h, rfl, rfl⟩
    exact ⟨rfl, h⟩

lemma starY_snd (i : Fin t) (b : Fin 4) :
    (starY (Et t) (i, b)).2 = ({b} : Finset (Fin 4)).image fun b => ((i, b) : RV t) := by
  simp [starY]

lemma Kc_snd (i : Fin t) :
    (Kc i).2 = ({0, 3} : Finset (Fin 4)).image fun b => ((i, b) : RV t) := rfl

lemma Lc_snd (i : Fin t) :
    (Lc i).2 = ({2, 3} : Finset (Fin 4)).image fun b => ((i, b) : RV t) := rfl

/-- 路 `pth i r` の要素は、複製 `i` と番号 `r` を読み出せる。 -/
lemma elem_key {K : Pair (LV t) (RV t)} {i : Fin t} {r : Fin 4} (h : Node.el K ∈ pth i r) :
    cp K = {i} ∧ code (sgn K) = r := by
  fin_cases r <;>
    simp only [pth, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, List.mem_cons,
      Node.el.injEq, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl <;>
    first
      | exact read_off (starX_snd _ _) (by decide) (by decide)
      | exact read_off (starY_snd _ _) (by decide) (by decide)
      | exact read_off (Kc_snd _) (by decide) (by decide)
      | exact read_off (Lc_snd _) (by decide) (by decide)

/-- **カットの下界。** 互いに要素を共有しない `4t` 本の路があるので、カットは `4t` 個以上。 -/
theorem card_cut_ge {C : Finset (Pair (LV t) (RV t))} (hC : IsCut (Et t) C) : 4 * t ≤ C.card := by
  have hp : ∀ p : Fin t × Fin 4, ∃ K ∈ C, Node.el K ∈ pth p.1 p.2 := fun p => by
    obtain ⟨x, y, h⟩ := pth_mem p.1 p.2
    exact hC.2 x y _ h
  choose f hfC hfp using hp
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 := elem_key (hfp p)
    have h2 := elem_key (hfp q)
    rw [hpq] at h1
    exact Prod.ext (Finset.singleton_injective (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2)
  calc 4 * t = (Finset.univ : Finset (Fin t × Fin 4)).card := by simp [mul_comm]
    _ ≤ C.card := Finset.card_le_card_of_injOn f (by intro p _; exact hfC p) hinj.injOn

/-! ## 主定理 -/

/-- **研究速報の定理 1 の後半（非有界性）の構成。** 任意の `t ≥ 1` について、`B_t`（`B₀` の `t` 個の複製の
`y_3` を新しい左頂点 `z` で結んだもの）は `R = 1` で、`K_s` の要素（どれも二部クリーク）`3t` 個以下の被覆をもち、
カットはすべて `4t` 個以上（ちょうど `4t` 個のカットも存在する）。被覆の側は上界だけで、最小被覆の値は述べない。 -/
theorem main (ht : 0 < t) :
    R (Et t) = 1 ∧
      (∃ F : Finset (Pair (LV t) (RV t)),
        (∀ K ∈ F, InKs (Et t) K) ∧ (∀ K ∈ F, Gm.IsBiclique (Et t) K) ∧ Covers (Et t) F ∧
          F.card ≤ 3 * t) ∧
      (∀ C, IsCut (Et t) C → 4 * t ≤ C.card) ∧
      (∃ C, IsCut (Et t) C ∧ C.card = 4 * t) :=
  ⟨R_eq_one ht, ⟨coverF t, coverF_inKs, coverF_isBiclique, coverF_covers, card_coverF⟩,
    fun _ hC => card_cut_ge hC, ⟨cutY t, cutY_isCut, card_cutY⟩⟩

/-- **差は非有界。** 任意の `N` について、`R = 1` で、ある被覆（`K_s` の要素で、どれも二部クリーク）より
`N` 個以上大きいカットしかもたない二部グラフがある（カットは存在する）。 -/
theorem gap_unbounded (N : ℕ) :
    ∃ t, 0 < t ∧ R (Et t) = 1 ∧
      ∃ F : Finset (Pair (LV t) (RV t)), (∀ K ∈ F, InKs (Et t) K) ∧
        (∀ K ∈ F, Gm.IsBiclique (Et t) K) ∧ Covers (Et t) F ∧
        (∀ C, IsCut (Et t) C → F.card + N ≤ C.card) ∧ ∃ C, IsCut (Et t) C := by
  obtain ⟨hR, ⟨F, hF1, hFb, hF2, hF3⟩, hC, ⟨C₀, hC₀, -⟩⟩ := main (t := N + 1) (Nat.succ_pos N)
  exact ⟨N + 1, Nat.succ_pos N, hR, F, hF1, hFb, hF2,
    fun C hc => by have := hC C hc; omega, C₀, hC₀⟩

/-! ## 連結性（研究速報の「連結グラフ上で」） -/

/-- `B_t` を頂点集合 `左 ⊕ 右` 上の単純グラフとして見たもの。辺は `Et t` の辺だけ。 -/
def Gr (t : ℕ) : SimpleGraph (LV t ⊕ RV t) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl x, .inr y => Et t x y
    | _, _ => False

lemma gr_adj_iff (x : LV t) (y : RV t) : (Gr t).Adj (.inl x) (.inr y) ↔ Et t x y := by
  rw [Gr, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id False.elim, fun h => ⟨Sum.inl_ne_inr, Or.inl h⟩⟩

lemma gr_not_adj_inl (x x' : LV t) : ¬ (Gr t).Adj (.inl x) (.inl x') := by
  rw [Gr, SimpleGraph.fromRel_adj]
  exact fun h => h.2.elim False.elim False.elim

lemma gr_not_adj_inr (y y' : RV t) : ¬ (Gr t).Adj (.inr y) (.inr y') := by
  rw [Gr, SimpleGraph.fromRel_adj]
  exact fun h => h.2.elim False.elim False.elim

/-- どの頂点も `z` から到達できる。 -/
lemma reach_z (v : LV t ⊕ RV t) : (Gr t).Reachable (.inl (.inr ())) v := by
  have e : ∀ (i : Fin t) (a b : Fin 4), Mkyo a b = true →
      (Gr t).Adj (.inl (.inl (i, a))) (.inr (i, b)) := fun i a b h => (gr_adj_iff _ _).2 ⟨rfl, h⟩
  have y2 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inr (i, 2)) := fun i =>
    ((gr_adj_iff (.inr ()) (i, 2)).2 rfl).reachable
  have x0 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inl (.inl (i, 0))) := fun i =>
    (y2 i).trans (e i 0 2 (by decide)).symm.reachable
  have x1 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inl (.inl (i, 1))) := fun i =>
    (y2 i).trans (e i 1 2 (by decide)).symm.reachable
  have x3 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inl (.inl (i, 3))) := fun i =>
    (y2 i).trans (e i 3 2 (by decide)).symm.reachable
  have y0 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inr (i, 0)) := fun i =>
    (x1 i).trans (e i 1 0 (by decide)).reachable
  have y1 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inr (i, 1)) := fun i =>
    (x0 i).trans (e i 0 1 (by decide)).reachable
  have y3 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inr (i, 3)) := fun i =>
    (x0 i).trans (e i 0 3 (by decide)).reachable
  have x2 : ∀ i : Fin t, (Gr t).Reachable (.inl (.inr ())) (.inl (.inl (i, 2))) := fun i =>
    (y0 i).trans (e i 2 0 (by decide)).symm.reachable
  rcases v with ((⟨i, a⟩ | u) | ⟨i, b⟩)
  · fin_cases a
    exacts [x0 i, x1 i, x2 i, x3 i]
  · cases u
    exact SimpleGraph.Reachable.rfl
  · fin_cases b
    exacts [y0 i, y1 i, y2 i, y3 i]

/-- **`B_t` は連結。** -/
theorem gr_connected : (Gr t).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach_z u).symm.trans (reach_z v), ⟨.inl (.inr ())⟩⟩

/-- **差は連結グラフ上で非有界**（研究速報の定理 1 の後半。被覆は `K_s` の要素で、どれも二部クリーク）。 -/
theorem gap_unbounded_connected (N : ℕ) :
    ∃ t, 0 < t ∧ (Gr t).Connected ∧ R (Et t) = 1 ∧
      ∃ F : Finset (Pair (LV t) (RV t)), (∀ K ∈ F, InKs (Et t) K) ∧
        (∀ K ∈ F, Gm.IsBiclique (Et t) K) ∧ Covers (Et t) F ∧
        (∀ C, IsCut (Et t) C → F.card + N ≤ C.card) ∧ ∃ C, IsCut (Et t) C := by
  obtain ⟨t, ht, hR, hF⟩ := gap_unbounded N
  exact ⟨t, ht, gr_connected, hR, hF⟩

end Unbounded

end BicliqueCover
