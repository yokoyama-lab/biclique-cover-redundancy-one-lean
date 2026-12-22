import BicliqueCover.Upper

/-! 次の目標: 両側 2 頂点以上の二部クリークは、ある `K_i` か `L_i` に含まれる（R(B)=1 の土台）。 -/

namespace BicliqueCover

open LT RT

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

/-- ドミノ間の辺 `a_i b_j` を通る 4 閉路は無い（長さ 3・4 の閉路が無いことから）。
`(k,x)` は `a_i` 以外の左頂点、`(m,y)` は `b_j` 以外の右頂点。 -/
lemma no_square_through_cross (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {i j k m : Fin n} {x : LT} {y : RT} (hij : arc i j)
    (e1 : Edge arc (k, x) (j, .b)) (e2 : Edge arc (i, .a) (m, y)) (e3 : Edge arc (k, x) (m, y))
    (hl : (k, x) ≠ (i, .a)) (hr : (m, y) ≠ (j, .b)) : False := by
  rcases e1 with ⟨h1, -⟩ | ⟨h1x, -, h1⟩ <;> rcases e2 with ⟨h2, -⟩ | ⟨-, h2y, h2⟩ <;>
    rcases e3 with ⟨h3', -⟩ | ⟨-, -, h3'⟩
  · have h1 : k = j := h1; have h2 : i = m := h2; have h3' : k = m := h3'
    subst h1; subst h2; subst h3'
    exact ho.irrefl _ hij
  · have h1 : k = j := h1; have h2 : i = m := h2
    subst h1; subst h2
    exact ho.asymm _ _ hij h3'
  · have h1 : k = j := h1; have h3' : k = m := h3'; have h2y : y = .b := h2y
    subst h1; subst h3'; subst h2y
    exact hr rfl
  · have h1 : k = j := h1
    subst h1
    exact h3 _ _ _ (Or.inl hij) (Or.inl h3') (Or.inr h2)
  · have h2 : i = m := h2; have h3' : k = m := h3'; have h1x : x = .a := h1x
    subst h2; subst h3'; subst h1x
    exact hl rfl
  · have h2 : i = m := h2
    subst h2
    exact h3 _ _ _ (Or.inl hij) (Or.inr h1) (Or.inl h3')
  · have h3' : k = m := h3'
    subst h3'
    exact h3 _ _ _ (Or.inl h2) (Or.inl h1) (Or.inr hij)
  · have h1x : x = .a := h1x; have h2y : y = .b := h2y
    subst h1x; subst h2y
    exact h4 i j k m (Or.inl hij) (Or.inr h1) (Or.inl h3') (Or.inr h2)
      (fun h => hl (by rw [h])) (fun h => hr (by rw [h]))

/-- ドミノ 1 個の中の有限検査（左右の部分集合 8×8 通り）。 -/
lemma local_check : ∀ A' : Finset LT, ∀ D' : Finset RT, 2 ≤ A'.card → 2 ≤ D'.card →
    (∀ x ∈ A', ∀ y ∈ D', dom x y = true) →
    (A' ⊆ {.a, .z} ∧ D' ⊆ {.b, .c}) ∨ (A' ⊆ {.d, .z} ∧ D' ⊆ {.e, .c}) := by
  decide

/-- **両側 2 頂点以上の二部クリークは、ある `K_i` か `L_i` に含まれる。** -/
theorem big_biclique_in_domino (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {X : Bic n} (hB : ∀ l ∈ X.1, ∀ r ∈ X.2, Edge arc l r)
    (hA : 2 ≤ X.1.card) (hD : 2 ≤ X.2.card) :
    ∃ i, (X.1 ⊆ (bicK i).1 ∧ X.2 ⊆ (bicK i).2) ∨ (X.1 ⊆ (bicL i).1 ∧ X.2 ⊆ (bicL i).2) := by
  classical
  -- 1. ドミノ間の辺を含まない
  have hsame : ∀ l ∈ X.1, ∀ r ∈ X.2, l.1 = r.1 := by
    rintro ⟨i, x⟩ hl ⟨j, y⟩ hr
    by_contra hne
    obtain ⟨rfl, rfl, hij⟩ := (show x = .a ∧ y = .b ∧ arc i j from by
      rcases hB _ hl _ hr with ⟨h, -⟩ | h
      · exact absurd h hne
      · exact h)
    obtain ⟨⟨k, x'⟩, hl', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < X.1.card) (i, LT.a)
    obtain ⟨⟨m, y'⟩, hr', hner⟩ := Finset.exists_mem_ne (by omega : 1 < X.2.card) (j, RT.b)
    exact no_square_through_cross ho h3 h4 hij (hB _ hl' _ hr) (hB _ hl _ hr') (hB _ hl' _ hr')
      hne' hner
  -- 2. 添字はすべて同じ
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.1 (by omega : 0 < X.1.card)
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.1 (by omega : 0 < X.2.card)
  set i := l₀.1 with hi
  have hLi : ∀ l ∈ X.1, l.1 = i := fun l hl => (hsame l hl r₀ hr₀).trans (hsame l₀ hl₀ r₀ hr₀).symm
  have hRi : ∀ r ∈ X.2, r.1 = i := fun r hr => (hsame l₀ hl₀ r hr).symm
  -- 3. 局所化して有限検査
  let A' : Finset LT := Finset.univ.filter fun x => (i, x) ∈ X.1
  let D' : Finset RT := Finset.univ.filter fun y => (i, y) ∈ X.2
  have hAsub : X.1 ⊆ A'.image (fun x => (i, x)) := by
    rintro ⟨j, x⟩ hl
    have : j = i := hLi _ hl
    subst this
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩
  have hDsub : X.2 ⊆ D'.image (fun y => (i, y)) := by
    rintro ⟨j, y⟩ hr
    have : j = i := hRi _ hr
    subst this
    exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩
  have hA' : 2 ≤ A'.card := hA.trans ((Finset.card_le_card hAsub).trans Finset.card_image_le)
  have hD' : 2 ≤ D'.card := hD.trans ((Finset.card_le_card hDsub).trans Finset.card_image_le)
  have hdom : ∀ x ∈ A', ∀ y ∈ D', dom x y = true := by
    intro x hx y hy
    rcases hB _ (Finset.mem_filter.1 hx).2 _ (Finset.mem_filter.1 hy).2 with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · exact absurd h (ho.irrefl _)
  refine ⟨i, ?_⟩
  rcases local_check A' D' hA' hD' hdom with ⟨hA'', hD''⟩ | ⟨hA'', hD''⟩
  · left
    refine ⟨fun l hl => ?_, fun r hr => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hAsub hl)
      have := hA'' hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp [bicK]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hDsub hr)
      have := hD'' hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp [bicK]
  · right
    refine ⟨fun l hl => ?_, fun r hr => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hAsub hl)
      have := hA'' hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp [bicL]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hDsub hr)
      have := hD'' hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp [bicL]

end BicliqueCover
