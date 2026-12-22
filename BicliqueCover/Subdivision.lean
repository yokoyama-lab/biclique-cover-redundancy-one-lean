import BicliqueCover.Main
import BicliqueCover.RedundancyOne

/-!
# 細分 `G'`: 各辺を長さ 3 の道に置き換える（研究速報 定理 2 の前処理）

向き付けられた `G`（`arc`、`Oriented`）の各弧 `e = (i → j)` を道 `i → (e,0) → (e,1) → j`
（内点 2 個は `e` 専用）に置き換えたグラフ `G'` について

* `G'` は向き付けられ（`subdiv_oriented`）、長さ 3 の閉路も 4 の閉路も持たない
  （`subdiv_noTriangle`, `subdiv_noSquare`。`G` 側には `Oriented` 以外の仮定は要らない）、
* `τ(G') = τ(G) + |E(G)|`（`subdiv_vcNumber`。`|E(G)|` は弧の本数 `numArcs`、
  `numArcs_eq_card_edges` で辺の本数と一致）、
* 頂点数は `|V(G)| + 2|E(G)|`（`subdiv_card`）。

`G'` の頂点の型は `Fin n ⊕ (弧 × Bool)` で作り、`Fintype.equivFin` で `Fin N` に移して
既存の述語 `Oriented` / `NoTriangle` / `NoSquare` / `IsVCNumber`（`Fin N` 上）をそのまま使う。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Subdiv

open Classical

variable {n : ℕ} (arc : Fin n → Fin n → Prop)

/-- `G` の弧（向き付けた辺）。 -/
abbrev Arcs := {p : Fin n × Fin n // arc p.1 p.2}

/-- 弧の本数（向き付けなので `|E(G)|` に等しい。`numArcs_eq_card_edges`）。 -/
noncomputable def numArcs : ℕ := Fintype.card (Arcs arc)

/-- `G'` の頂点: 元の頂点 `inl i` と、弧 `e = (i, j)` ごとの内点 `inr (e, false)`（`i` 側）と
`inr (e, true)`（`j` 側）。 -/
abbrev V' := Fin n ⊕ (Arcs arc × Bool)

/-- `G'` の弧: `i → (e, false) → (e, true) → j`（`e = (i, j)`）。 -/
def sarc : V' arc → V' arc → Prop
  | .inl i, .inr (e, b) => b = false ∧ e.1.1 = i
  | .inr (e, b), .inr (e', b') => e = e' ∧ b = false ∧ b' = true
  | .inr (e, b), .inl j => b = true ∧ e.1.2 = j
  | .inl _, .inl _ => False

/-- 向きを忘れた隣接。 -/
def sadj (u v : V' arc) : Prop := sarc arc u v ∨ sarc arc v u

variable {arc}

lemma sadj_inl_inl (i j : Fin n) : ¬ sadj arc (.inl i) (.inl j) := by
  simp [sadj, sarc]

lemma sadj_false (e : Arcs arc) (w : V' arc) :
    sadj arc (.inr (e, false)) w ↔ w = .inl e.1.1 ∨ w = .inr (e, true) := by
  rcases w with j | ⟨e', b'⟩
  · simp [sadj, sarc, eq_comm]
  · cases b' <;> simp [sadj, sarc, eq_comm]

lemma sadj_true (e : Arcs arc) (w : V' arc) :
    sadj arc (.inr (e, true)) w ↔ w = .inr (e, false) ∨ w = .inl e.1.2 := by
  rcases w with j | ⟨e', b'⟩
  · simp [sadj, sarc, eq_comm]
  · cases b' <;> simp [sadj, sarc, eq_comm]

lemma sadj_comm {u v : V' arc} : sadj arc u v ↔ sadj arc v u := Or.comm

lemma sadj_false_right (e : Arcs arc) (w : V' arc) :
    sadj arc w (.inr (e, false)) ↔ w = .inl e.1.1 ∨ w = .inr (e, true) := by
  rw [sadj_comm, sadj_false]

lemma sadj_true_right (e : Arcs arc) (w : V' arc) :
    sadj arc w (.inr (e, true)) ↔ w = .inr (e, false) ∨ w = .inl e.1.2 := by
  rw [sadj_comm, sadj_true]

/-- 内点 `v` を通る 4 閉路 `u - v - w - m - u`（`u ≠ w`, `v ≠ m`）は無い。 -/
lemma no_square_at_inner {u v w m : V' arc} (h1 : sadj arc u v) (h2 : sadj arc v w)
    (h3 : sadj arc w m) (h4 : sadj arc m u) (huw : u ≠ w) (hvm : v ≠ m)
    (hv : ∃ e b, v = .inr (e, b)) : False := by
  obtain ⟨e, b, rfl⟩ := hv
  cases b
  · -- `v = (e, false)` の隣は `inl e.1.1` と `(e, true)` だけ
    simp only [sadj_false, sadj_false_right] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact huw rfl
    · simp only [sadj_true] at h3
      rcases h3 with rfl | rfl
      · exact hvm rfl
      · exact sadj_inl_inl _ _ h4
    · simp only [sadj_true_right] at h4
      rcases h4 with rfl | rfl
      · exact hvm rfl
      · exact sadj_inl_inl _ _ h3
    · exact huw rfl
  · -- `v = (e, true)` の隣は `(e, false)` と `inl e.1.2` だけ
    simp only [sadj_true, sadj_true_right] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact huw rfl
    · simp only [sadj_false_right] at h4
      rcases h4 with rfl | rfl
      · exact sadj_inl_inl _ _ h3
      · exact hvm rfl
    · simp only [sadj_false] at h3
      rcases h3 with rfl | rfl
      · exact sadj_inl_inl _ _ h4
      · exact hvm rfl
    · exact huw rfl

/-- 内点 `v` を通る 3 閉路は無い（`G` にループが無いことを使う）。 -/
lemma no_triangle_at_inner (ho : Oriented arc) {u v w : V' arc} (h1 : sadj arc u v)
    (h2 : sadj arc v w) (h3 : sadj arc w u) (hv : ∃ e b, v = .inr (e, b)) : False := by
  obtain ⟨e, b, rfl⟩ := hv
  have hloop : e.1.1 ≠ e.1.2 := fun h => ho.irrefl _ (h ▸ e.2)
  cases b
  · simp only [sadj_false, sadj_false_right] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact sadj_inl_inl _ _ h3
    · simp only [sadj_true] at h3
      rcases h3 with h | h
      · simp at h
      · exact hloop (by simpa using h)
    · simp only [sadj_true_right] at h3
      rcases h3 with h | h
      · simp at h
      · exact hloop (by simpa using h)
    · simp only [sadj_true] at h3
      rcases h3 with h | h <;> simp at h
  · simp only [sadj_true, sadj_true_right] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp only [sadj_false] at h3
      rcases h3 with h | h <;> simp at h
    · simp only [sadj_false_right] at h3
      rcases h3 with h | h
      · exact hloop (by simpa using h.symm)
      · simp at h
    · simp only [sadj_false] at h3
      rcases h3 with h | h
      · exact hloop (by simpa using h.symm)
      · simp at h
    · exact sadj_inl_inl _ _ h3

lemma sarc_irrefl (u : V' arc) : ¬ sarc arc u u := by
  rcases u with i | ⟨e, b⟩ <;> simp [sarc]

lemma sarc_asymm (u v : V' arc) : sarc arc u v → ¬ sarc arc v u := by
  rcases u with i | ⟨e, b⟩ <;> rcases v with j | ⟨e', b'⟩ <;> simp only [sarc]
  · simp
  · rintro ⟨rfl, -⟩ ⟨h, -⟩; cases h
  · rintro ⟨rfl, -⟩ ⟨h, -⟩; cases h
  · rintro ⟨-, rfl, -⟩ ⟨-, -, h⟩; cases h

lemma inner_or_inl (v : V' arc) : (∃ e b, v = .inr (e, b)) ∨ ∃ i, v = .inl i := by
  rcases v with i | ⟨e, b⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨e, b, rfl⟩

/-! ## `Fin N` へ移す -/

variable (arc)

/-- `G'` の頂点数。 -/
noncomputable def N : ℕ := Fintype.card (V' arc)

/-- 頂点の番号付け。 -/
noncomputable def σ : V' arc ≃ Fin (N arc) := Fintype.equivFin (V' arc)

/-- **細分 `G'` の向き付け**（`Fin N` 上）。 -/
noncomputable def subdivArc (u v : Fin (N arc)) : Prop :=
  sarc arc ((σ arc).symm u) ((σ arc).symm v)

variable {arc}

lemma adj_subdiv {u v : Fin (N arc)} :
    Adj (subdivArc arc) u v ↔ sadj arc ((σ arc).symm u) ((σ arc).symm v) := Iff.rfl

theorem subdiv_card : N arc = n + 2 * numArcs arc := by
  simp only [N, V', Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    numArcs]
  ring

theorem subdiv_oriented : Oriented (subdivArc arc) :=
  ⟨fun _ => sarc_irrefl _, fun _ _ => sarc_asymm _ _⟩

theorem subdiv_noTriangle (ho : Oriented arc) : NoTriangle (subdivArc arc) := by
  intro i j k hij hjk hki
  rw [adj_subdiv] at hij hjk hki
  rcases inner_or_inl ((σ arc).symm i) with hi | ⟨a, ha⟩
  · exact no_triangle_at_inner ho hki hij hjk hi
  rcases inner_or_inl ((σ arc).symm j) with hj | ⟨b, hb⟩
  · exact no_triangle_at_inner ho hij hjk hki hj
  rw [ha, hb] at hij
  exact sadj_inl_inl _ _ hij

theorem subdiv_noSquare : NoSquare (subdivArc arc) := by
  intro i j k m hij hjk hkm hmi hik hjm
  rw [adj_subdiv] at hij hjk hkm hmi
  have hik' : (σ arc).symm i ≠ (σ arc).symm k := fun h => hik ((σ arc).symm.injective h)
  have hjm' : (σ arc).symm j ≠ (σ arc).symm m := fun h => hjm ((σ arc).symm.injective h)
  rcases inner_or_inl ((σ arc).symm j) with hj | ⟨b, hb⟩
  · exact no_square_at_inner hij hjk hkm hmi hik' hjm' hj
  rcases inner_or_inl ((σ arc).symm i) with hi | ⟨a, ha⟩
  · exact no_square_at_inner hmi hij hjk hkm (Ne.symm hjm') hik' hi
  rw [ha, hb] at hij
  exact sadj_inl_inl _ _ hij

/-! ## `τ(G') = τ(G) + |E(G)|` -/

/-- `G'` の頂点被覆（`V'` 上）。 -/
def IsVC' (S : Finset (V' arc)) : Prop := ∀ u v, sarc arc u v → u ∈ S ∨ v ∈ S

/-- 上界: `G` の頂点被覆 `S` に、弧ごとに内点を 1 個足す（始点が `S` にあれば終点側、なければ始点側）。 -/
noncomputable def lift (S : Finset (Fin n)) : Finset (V' arc) :=
  S.map Function.Embedding.inl ∪
    Finset.univ.map ⟨fun e : Arcs arc => Sum.inr (e, decide (e.1.1 ∈ S)), fun e e' h => by
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.1⟩

lemma lift_card (S : Finset (Fin n)) : (lift (arc := arc) S).card = S.card + numArcs arc := by
  rw [lift, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_univ]
  · rfl
  · rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hu hu'
    obtain ⟨i, -, rfl⟩ := hu
    obtain ⟨e, he⟩ := hu'
    cases he

lemma lift_isVC {S : Finset (Fin n)} (hS : IsVC arc S) : IsVC' (lift (arc := arc) S) := by
  have memL : ∀ i ∈ S, (Sum.inl i : V' arc) ∈ lift S := fun i hi => by
    simp [lift, hi]
  have memR : ∀ e : Arcs arc, (Sum.inr (e, decide (e.1.1 ∈ S)) : V' arc) ∈ lift S := fun e => by
    simp [lift]
  rintro (i | ⟨e, b⟩) (j | ⟨e', b'⟩) h <;> simp only [sarc] at h
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hi : e'.1.1 ∈ S
    · exact Or.inl (memL _ hi)
    · have := memR e'
      simp only [hi, decide_false] at this
      exact Or.inr this
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hi : e.1.1 ∈ S
    · have := memR e
      simp only [hi, decide_true] at this
      exact Or.inl this
    · rcases hS _ _ e.2 with h | h
      · exact (hi h).elim
      · exact Or.inr (memL _ h)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    by_cases hi : e.1.1 ∈ S
    · have := memR e
      simp only [hi, decide_true] at this
      exact Or.inr this
    · have := memR e
      simp only [hi, decide_false] at this
      exact Or.inl this

/-- 下界: `G'` の頂点被覆 `S'` から、`|S| + |E(G)| ≤ |S'|` となる `G` の頂点被覆 `S` を作る。 -/
lemma lower (S' : Finset (V' arc)) (hS' : IsVC' S') :
    ∃ S : Finset (Fin n), IsVC arc S ∧ S.card + numArcs arc ≤ S'.card := by
  -- 両端とも `S'` に無い弧
  let bad : Finset (Arcs arc) :=
    Finset.univ.filter fun e => (Sum.inl e.1.1 : V' arc) ∉ S' ∧ (Sum.inl e.1.2 : V' arc) ∉ S'
  refine ⟨S'.toLeft ∪ bad.image (fun e => e.1.1), ?_, ?_⟩
  · intro i j hij
    by_cases hi : (Sum.inl i : V' arc) ∈ S'
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_toLeft.2 hi))
    by_cases hj : (Sum.inl j : V' arc) ∈ S'
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_toLeft.2 hj))
    refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨(i, j), hij⟩, ?_, rfl⟩))
    simp [bad, hi, hj]
  · -- 内点の側の数え上げ
    let be : Arcs arc → Bool := fun e => decide ((Sum.inr (e, false) : V' arc) ∉ S')
    have hbe : ∀ e, (e, be e) ∈ S'.toRight := by
      intro e
      rw [Finset.mem_toRight]
      by_cases h : (Sum.inr (e, false) : V' arc) ∈ S'
      · simp [be, h]
      · have := hS' (Sum.inr (e, false)) (Sum.inr (e, true)) ⟨rfl, rfl, rfl⟩
        simp only [h, false_or] at this
        simpa [be, h] using this
    have hbad : ∀ e ∈ bad, be e = false ∧ (e, true) ∈ S'.toRight := by
      intro e he
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have h1 := hS' (Sum.inl e.1.1) (Sum.inr (e, false)) ⟨rfl, rfl⟩
      have h2 := hS' (Sum.inr (e, true)) (Sum.inl e.1.2) ⟨rfl, rfl⟩
      simp only [he.1, false_or] at h1
      simp only [he.2, or_false] at h2
      exact ⟨by simp [be, h1], Finset.mem_toRight.2 h2⟩
    have hA : (Finset.univ.image fun e => (e, be e)).card = numArcs arc := by
      rw [Finset.card_image_of_injective _ (fun e e' h => by simpa using congrArg Prod.fst h)]
      rfl
    have hB : (bad.image fun e => (e, true)).card = bad.card :=
      Finset.card_image_of_injective _ (fun e e' h => by simpa using congrArg Prod.fst h)
    have hdisj : Disjoint (Finset.univ.image fun e => (e, be e)) (bad.image fun e => (e, true)) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨e', he', h⟩ := Finset.mem_image.1 hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h⟩ := h
      subst h1
      rw [(hbad _ he').1] at h
      cases h
    have hsub : (Finset.univ.image fun e => (e, be e)) ∪ (bad.image fun e => (e, true)) ⊆
        S'.toRight := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hp
        exact hbe e
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
        exact (hbad e he).2
    have hR : numArcs arc + bad.card ≤ S'.toRight.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hA, hB] at this
      exact this
    have hL := Finset.card_union_le S'.toLeft (bad.image fun e => e.1.1)
    have hI := Finset.card_image_le (s := bad) (f := fun e => e.1.1)
    have hS := Finset.card_toLeft_add_card_toRight (u := S')
    omega

/-- `τ(G') = τ(G) + |E(G)|`（`V'` 上の形）。 -/
lemma vcNumber' {t : ℕ} (ht : IsVCNumber arc t) :
    IsLeast {k | ∃ S' : Finset (V' arc), IsVC' S' ∧ S'.card = k} (t + numArcs arc) := by
  obtain ⟨⟨S, hS, rfl⟩, hmin⟩ := ht
  refine ⟨⟨lift S, lift_isVC hS, lift_card S⟩, ?_⟩
  rintro k ⟨S', hS', rfl⟩
  obtain ⟨S, hS, hle⟩ := lower S' hS'
  have := hmin ⟨S, hS, rfl⟩
  omega

lemma isVC_iff (S : Finset (Fin (N arc))) :
    IsVC (subdivArc arc) S ↔ IsVC' (S.map (σ arc).symm.toEmbedding) := by
  constructor
  · intro h u v huv
    have := h (σ arc u) (σ arc v) (by simpa [subdivArc] using huv)
    simpa [Finset.mem_map_equiv] using this
  · intro h u v huv
    have := h _ _ huv
    simpa [Finset.mem_map_equiv] using this

/-- **`τ(G') = τ(G) + |E(G)|`**（`Fin N` 上、既存の `IsVCNumber` の形）。 -/
theorem subdiv_vcNumber {t : ℕ} (ht : IsVCNumber arc t) :
    IsVCNumber (subdivArc arc) (t + numArcs arc) := by
  obtain ⟨⟨S', hS', hcard⟩, hmin⟩ := vcNumber' ht
  refine ⟨⟨S'.map (σ arc).toEmbedding, ?_, by rw [Finset.card_map, hcard]⟩, ?_⟩
  · rw [isVC_iff, Finset.map_map]
    simpa using hS'
  · rintro k ⟨S, hS, rfl⟩
    rw [isVC_iff] at hS
    have := hmin ⟨_, hS, rfl⟩
    simpa using this

/-- 弧の本数は辺の本数（`i < j` で隣接する組の数）に等しい。 -/
theorem numArcs_eq_card_edges (ho : Oriented arc) :
    numArcs arc = (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Adj arc p.1 p.2).card := by
  rw [numArcs, Fintype.card_subtype]
  refine Finset.card_bij' (fun p _ => if p.1 < p.2 then p else p.swap)
    (fun p _ => if arc p.1 p.2 then p else p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have hne : i ≠ j := fun h' => ho.irrefl i (h' ▸ h)
    split_ifs with hlt
    · exact ⟨hlt, Or.inl h⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne), Or.inr h⟩
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    split_ifs with ha
    · exact ha
    · rcases h.2 with h' | h'
      · exact (ha h').elim
      · exact h'
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_cases hlt : i < j
    · simp [hlt, h]
    · simp [hlt, ho.asymm _ _ h]
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_cases ha : arc i j
    · simp [ha, h.1]
    · simp [ha, not_lt.2 h.1.le]

/-! ## 帰着全体: `G'` から作った `B` -/

/-- `G'` から作った `B` の最小二部クリーク辺被覆数は `2|V(G')| + τ(G) + |E(G)|`。 -/
theorem subdiv_coverNumber (ho : Oriented arc) {t : ℕ} (ht : IsVCNumber arc t) :
    IsCoverNumber (subdivArc arc) (2 * N arc + (t + numArcs arc)) :=
  coverNumber_eq subdiv_oriented (subdiv_noTriangle ho) subdiv_noSquare (subdiv_vcNumber ht)

/-- `G'` から作った `B` の冗長パラメータは 1（`G` が頂点を 1 個以上持つとき）。 -/
theorem subdiv_R_eq_one (ho : Oriented arc) (hn : 0 < n)
    [DecidableRel (Edge (subdivArc arc))] : Gm.R (Edge (subdivArc arc)) = 1 :=
  R_eq_one subdiv_oriented (subdiv_noTriangle ho) subdiv_noSquare
    (by rw [subdiv_card]; omega)

end Subdiv

end BicliqueCover
