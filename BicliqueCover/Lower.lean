import BicliqueCover.Defs

/-! 下界: 任意の辺被覆 `F` から頂点被覆 `S` で `2n + |S| ≤ |F|` となるものを作る。

原稿のように各二部クリークを極大に広げることはせず、次で数える。
* `F_k` = ドミノ `k` の内部辺を含む要素（左右ともに添字 `k` の頂点を持つ）。互いに素。
* `|F_k| ≥ 2`（`a_k b_k` と `d_k e_k` は同じ二部クリークに入らない）。
* `F_k` の要素がドミノ間の辺を含むなら `|F_k| ≥ 3`。
* 内部辺を持たない要素（純粋にドミノ間の辺だけのもの）は、
  長さ 4 の閉路が無いので、ある 1 頂点 `p` に全ての弧が接続する。
-/

namespace BicliqueCover

open LT RT

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

open Classical

/-- `X` はドミノ `k` の内部辺を含む（左右とも添字 `k` の頂点を持つ）。 -/
def Touch (k : Fin n) (X : Bic n) : Prop := (∃ l ∈ X.1, l.1 = k) ∧ (∃ r ∈ X.2, r.1 = k)

/-- `X` は内部辺を持たない。 -/
def Pure (X : Bic n) : Prop := ∀ l ∈ X.1, ∀ r ∈ X.2, l.1 ≠ r.1

/-- `X` に含まれる弧（`a_i ∈ A`, `b_j ∈ D`）はすべて `p` に接続する。 -/
def Center (X : Bic n) (p : Fin n) : Prop :=
  ∀ i j, (i, LT.a) ∈ X.1 → (j, RT.b) ∈ X.2 → i = p ∨ j = p

lemma edge_cross {i j : Fin n} {x : LT} {y : RT} (h : Edge arc (i, x) (j, y)) (hne : i ≠ j) :
    x = .a ∧ y = .b ∧ arc i j := by
  rcases h with ⟨h1, -⟩ | h
  · exact absurd h1 hne
  · exact h

lemma touch_unique (ho : Oriented arc) {X : Bic n}
    (hX : ∀ l ∈ X.1, ∀ r ∈ X.2, Edge arc l r)
    {k j : Fin n} (hk : Touch k X) (hj : Touch j X) : k = j := by
  by_contra hne
  obtain ⟨⟨⟨lk, x⟩, hl, rfl⟩, ⟨⟨rk, y⟩, hr, rfl⟩⟩ := hk
  obtain ⟨⟨⟨lj, x'⟩, hl', hlj⟩, ⟨⟨rj, y'⟩, hr', hrj⟩⟩ := hj
  simp only at hlj hrj hne
  subst hlj; subst hrj
  have e1 := edge_cross (hX _ hl _ hr') hne
  have e2 := edge_cross (hX _ hl' _ hr) (Ne.symm hne)
  exact ho.asymm _ _ e1.2.2 e2.2.2

lemma two_le_card_touch {F : Finset (Bic n)} (hF : IsCover arc F) (k : Fin n) :
    2 ≤ (F.filter (Touch k)).card := by
  obtain ⟨X, hX, hXa, hXb⟩ := hF.2 (k, .a) (k, .b) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨Y, hY, hYd, hYe⟩ := hF.2 (k, .d) (k, .e) (Or.inl ⟨rfl, rfl⟩)
  have : 1 < (F.filter (Touch k)).card := by
    refine Finset.one_lt_card.2 ⟨X, Finset.mem_filter.2 ⟨hX, ⟨_, hXa, rfl⟩, ⟨_, hXb, rfl⟩⟩,
      Y, Finset.mem_filter.2 ⟨hY, ⟨_, hYd, rfl⟩, ⟨_, hYe, rfl⟩⟩, ?_⟩
    rintro rfl
    have := (hF.1 X hX).2.2 _ hXa _ hYe
    simp [Edge, dom] at this
  omega

lemma three_le_card_touch (ho : Oriented arc) {F : Finset (Bic n)} (hF : IsCover arc F)
    {k : Fin n} {X : Bic n} (hX : X ∈ F) (hk : Touch k X)
    {i j : Fin n} {x : LT} {y : RT} (hl : (i, x) ∈ X.1) (hr : (j, y) ∈ X.2) (hne : i ≠ j) :
    3 ≤ (F.filter (Touch k)).card := by
  have hB := (hF.1 X hX).2.2
  obtain ⟨rfl, rfl, hij⟩ := edge_cross (hB _ hl _ hr) hne
  have memT : ∀ Z ∈ F, (k, LT.z) ∈ Z.1 ∨ (k, LT.a) ∈ Z.1 ∨ (k, LT.d) ∈ Z.1 →
      (k, RT.b) ∈ Z.2 ∨ (k, RT.c) ∈ Z.2 ∨ (k, RT.e) ∈ Z.2 → Z ∈ F.filter (Touch k) := by
    intro Z hZ h1 h2
    refine Finset.mem_filter.2 ⟨hZ, ?_, ?_⟩
    · rcases h1 with h | h | h <;> exact ⟨_, h, rfl⟩
    · rcases h2 with h | h | h <;> exact ⟨_, h, rfl⟩
  obtain ⟨Y, hY, hYd, hYe⟩ := hF.2 (k, .d) (k, .e) (Or.inl ⟨rfl, rfl⟩)
  have hXY : X ≠ Y := by
    rintro rfl
    have := hB _ hYd _ hr
    simp [Edge, dom] at this
  have hXmem : X ∈ F.filter (Touch k) := Finset.mem_filter.2 ⟨hX, hk⟩
  have hYmem : Y ∈ F.filter (Touch k) := memT Y hY (by simp [hYd]) (by simp [hYe])
  -- 第 3 の要素 `Z` を、`X` に入らない辺 `z_k b_k` か `a_k c_k` から取る。
  have key : ∃ Z ∈ F.filter (Touch k), Z ≠ X ∧ Z ≠ Y := by
    by_cases hzb : (k, LT.z) ∈ X.1 ∧ (k, RT.b) ∈ X.2
    · have hac : ¬ ((k, LT.a) ∈ X.1 ∧ (k, RT.c) ∈ X.2) := by
        rintro ⟨ha, hc⟩
        have e1 := hB _ hzb.1 _ hr
        have e2 := hB _ hl _ hc
        simp [Edge, dom] at e1 e2
        subst e1; subst e2
        exact ho.irrefl _ hij
      obtain ⟨Z, hZ, hZa, hZc⟩ := hF.2 (k, .a) (k, .c) (Or.inl ⟨rfl, rfl⟩)
      refine ⟨Z, memT Z hZ (by simp [hZa]) (by simp [hZc]), ?_, ?_⟩
      · rintro rfl; exact hac ⟨hZa, hZc⟩
      · rintro rfl
        have := (hF.1 Z hZ).2.2 _ hZa _ hYe
        simp [Edge, dom] at this
    · obtain ⟨Z, hZ, hZz, hZb⟩ := hF.2 (k, .z) (k, .b) (Or.inl ⟨rfl, rfl⟩)
      refine ⟨Z, memT Z hZ (by simp [hZz]) (by simp [hZb]), ?_, ?_⟩
      · rintro rfl; exact hzb ⟨hZz, hZb⟩
      · rintro rfl
        have := (hF.1 Z hZ).2.2 _ hYd _ hZb
        simp [Edge, dom] at this
  obtain ⟨Z, hZmem, hZX, hZY⟩ := key
  have : 2 < (F.filter (Touch k)).card :=
    Finset.two_lt_card.2 ⟨X, hXmem, Y, hYmem, Z, hZmem, hXY, Ne.symm hZX, Ne.symm hZY⟩
  omega

/-- 長さ 3 の閉路が無いので、ドミノ `k` の内部辺と弧 `i → j` を同時に含む二部クリークでは
`k ∈ {i, j}`。 -/
lemma touch_center (h3 : NoTriangle arc) {X : Bic n}
    (hB : ∀ l ∈ X.1, ∀ r ∈ X.2, Edge arc l r) {k : Fin n} (hk : Touch k X)
    {i j : Fin n} (hi : (i, LT.a) ∈ X.1) (hj : (j, RT.b) ∈ X.2) (hij : arc i j) :
    k = i ∨ k = j := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨⟨lk, x⟩, hl, hlk⟩, ⟨⟨rk, y⟩, hr, hrk⟩⟩ := hk
  simp only at hlk hrk
  subst hlk; subst hrk
  have e1 := edge_cross (hB _ hl _ hj) hc.2
  have e2 := edge_cross (hB _ hi _ hr) (Ne.symm hc.1)
  exact h3 i j _ (Or.inl hij) (Or.inr e1.2.2) (Or.inr e2.2.2)

/-- 長さ 4 の閉路が無いので、内部辺を持たない二部クリークの弧は 1 頂点に集まる。 -/
lemma pure_center (h4 : NoSquare arc) {X : Bic n}
    (hB : ∀ l ∈ X.1, ∀ r ∈ X.2, Edge arc l r) (hP : Pure X)
    {i₀ j₀ : Fin n} (hi₀ : (i₀, LT.a) ∈ X.1) (hj₀ : (j₀, RT.b) ∈ X.2) :
    ∃ p, Center X p := by
  have arcOf : ∀ i j, (i, LT.a) ∈ X.1 → (j, RT.b) ∈ X.2 → arc i j := fun i j hi hj =>
    (edge_cross (hB _ hi _ hj) (hP _ hi _ hj)).2.2
  have pair : ∀ i j k m, (i, LT.a) ∈ X.1 → (j, RT.b) ∈ X.2 → (k, LT.a) ∈ X.1 →
      (m, RT.b) ∈ X.2 → i = k ∨ j = m := by
    intro i j k m hi hj hk hm
    by_contra hc
    push Not at hc
    exact h4 i j k m (Or.inl (arcOf i j hi hj)) (Or.inr (arcOf k j hk hj))
      (Or.inl (arcOf k m hk hm)) (Or.inr (arcOf i m hi hm)) hc.1 hc.2
  by_cases hall : ∀ i j, (i, LT.a) ∈ X.1 → (j, RT.b) ∈ X.2 → i = i₀
  · exact ⟨i₀, fun i j hi hj => Or.inl (hall i j hi hj)⟩
  · push Not at hall
    obtain ⟨k, m, hk, hm, hki⟩ := hall
    have hmj : m = j₀ := ((pair i₀ j₀ k m hi₀ hj₀ hk hm).resolve_left (Ne.symm hki)).symm
    rw [hmj] at hm
    refine ⟨j₀, fun i' j' hi' hj' => Or.inr ?_⟩
    by_contra hne
    rcases pair k j₀ i₀ j' hk hm hi₀ hj' with h | h
    · exact hki h
    · exact hne h.symm

/-- 下界: 任意の辺被覆から、`2n + |S| ≤ |F|` を満たす頂点被覆 `S` が作れる。 -/
theorem lower_bound (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {F : Finset (Bic n)} (hF : IsCover arc F) :
    ∃ S, IsVC arc S ∧ 2 * n + S.card ≤ F.card := by
  -- ドミノ間の辺を含む `F_k` の要素がある添字
  let T : Finset (Fin n) := Finset.univ.filter fun k =>
    ∃ X ∈ F, Touch k X ∧ ∃ l ∈ X.1, ∃ r ∈ X.2, l.1 ≠ r.1
  let P : Finset (Bic n) := F.filter Pure
  let g : Bic n → Finset (Fin n) := fun X =>
    if h : ∃ p, Center X p then {h.choose} else ∅
  refine ⟨T ∪ P.biUnion g, ?_, ?_⟩
  · -- 頂点被覆であること
    intro i j hij
    obtain ⟨X, hX, hi, hj⟩ := hF.2 (i, .a) (j, .b) (Or.inr ⟨rfl, rfl, hij⟩)
    have hB := (hF.1 X hX).2.2
    by_cases hp : Pure X
    · have hc : ∃ p, Center X p := pure_center h4 hB hp hi hj
      have hgX : g X = {hc.choose} := by simp only [g, dif_pos hc]
      have hmem : hc.choose ∈ T ∪ P.biUnion g :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨X, Finset.mem_filter.2 ⟨hX, hp⟩, by rw [hgX]; exact Finset.mem_singleton_self _⟩)
      rcases hc.choose_spec i j hi hj with h | h
      · exact Or.inl (h ▸ hmem)
      · exact Or.inr (h ▸ hmem)
    · simp only [Pure, not_forall, not_not] at hp
      obtain ⟨l, hl, r, hr, hlr⟩ := hp
      have hk : Touch l.1 X := ⟨⟨l, hl, rfl⟩, ⟨r, hr, hlr.symm⟩⟩
      have hne : i ≠ j := fun h => ho.irrefl i (h ▸ hij)
      have hT : l.1 ∈ T := Finset.mem_filter.2
        ⟨Finset.mem_univ _, X, hX, hk, (i, .a), hi, (j, .b), hj, hne⟩
      rcases touch_center h3 hB hk hi hj hij with h | h
      · exact Or.inl (Finset.mem_union_left _ (h ▸ hT))
      · exact Or.inr (Finset.mem_union_left _ (h ▸ hT))
  · -- 数え上げ
    let Fk : Fin n → Finset (Bic n) := fun k => F.filter (Touch k)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) Fk := by
      intro k _ j _ hkj
      refine Finset.disjoint_filter.2 fun X hX hk hj => hkj ?_
      exact touch_unique ho (hF.1 X hX).2.2 hk hj
    have hU : (Finset.univ.biUnion Fk).card = ∑ k, (Fk k).card :=
      Finset.card_biUnion hdisj
    have hdisjP : Disjoint (Finset.univ.biUnion Fk) P := by
      rw [Finset.disjoint_left]
      intro X hX hXP
      obtain ⟨k, -, hXk⟩ := Finset.mem_biUnion.1 hX
      obtain ⟨-, ⟨l, hl, hlk⟩, ⟨r, hr, hrk⟩⟩ := Finset.mem_filter.1 hXk
      exact (Finset.mem_filter.1 hXP).2 l hl r hr (hlk.trans hrk.symm)
    have hsub : Finset.univ.biUnion Fk ∪ P ⊆ F := by
      intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · obtain ⟨k, -, hXk⟩ := Finset.mem_biUnion.1 h
        exact (Finset.mem_filter.1 hXk).1
      · exact (Finset.mem_filter.1 h).1
    have hF1 : ∑ k, (Fk k).card + P.card ≤ F.card := by
      rw [← hU, ← Finset.card_union_of_disjoint hdisjP]
      exact Finset.card_le_card hsub
    have hF2 : ∑ k : Fin n, (2 + if k ∈ T then 1 else 0) ≤ ∑ k, (Fk k).card := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs with hkT
      · obtain ⟨-, X, hX, hk, l, hl, r, hr, hlr⟩ := Finset.mem_filter.1 hkT
        obtain ⟨i, x⟩ := l
        obtain ⟨j, y⟩ := r
        exact three_le_card_touch ho hF hX hk hl hr hlr
      · simpa using two_le_card_touch hF k
    have hF3 : ∑ k : Fin n, (2 + if k ∈ T then 1 else 0) = 2 * n + T.card := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    have hg : (P.biUnion g).card ≤ P.card := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ X ∈ P, (g X).card ≤ ∑ X ∈ P, 1 := by
            apply Finset.sum_le_sum
            intro X _
            simp only [g]
            split_ifs <;> simp
        _ = P.card := by simp
    have hS := Finset.card_union_le T (P.biUnion g)
    omega

end BicliqueCover
