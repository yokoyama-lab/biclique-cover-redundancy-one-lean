import BicliqueCover.Cuts

/-!
# 路についての一般の補題

* `IsPath.mem_rel_end`, `IsPath.mem_V`: 路の要素は終点以上で、台に属する。
* `IsPath.eq_of_subset`: 同じ端点の 2 本の路で、片方の要素がすべてもう片方に現れるなら等しい。
* `mem_paths_el`: `P(x,y)` の路の要素は `x, y` を含む `K_s(B)` の要素。
* `exists_path_through_two`, `two_le_pathCount_of_incomp`: 2 要素を通る路と、比較不能な 2 要素があるときの路の数。
* `exists_maximal`: 二部クリークは極大二部クリークに広がる。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Gm

/-! ## 有向路の一般の補題 -/

section Path

variable {N : Type*} {V : N → Prop} {r : N → N → Prop}

/-- 路の要素は終点と等しいか、終点より `r` で手前にある。 -/
lemma IsPath.mem_rel_end (tr : ∀ a b c, r a b → r b c → r a c) :
    ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → ∀ w ∈ l, w = t ∨ r w t
  | [], _, _, h => h.elim
  | [_], _, _, h => by
    intro w hw
    rw [List.mem_singleton] at hw
    exact Or.inl (hw ▸ h.2.1)
  | _ :: _ :: _, _, _, h => by
    obtain ⟨rfl, hc, hp⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · rcases IsPath.rel_end tr hp with he | h'
      · exact Or.inr (he ▸ hc.2.2.1)
      · exact Or.inr (tr _ _ _ hc.2.2.1 h')
    · exact IsPath.mem_rel_end tr hp w hw

/-- 路の要素は台 `V` に属する。 -/
lemma IsPath.mem_V : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → ∀ w ∈ l, V w
  | [], _, _, h => h.elim
  | [_], _, _, h => by
    intro w hw
    rw [List.mem_singleton] at hw
    exact hw ▸ h.2.2
  | _ :: _ :: _, _, _, h => by
    obtain ⟨rfl, hc, hp⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hc.1
    · exact IsPath.mem_V hp w hw

/-- 狭義に単調な列の 2 要素は等しいか比較可能。 -/
lemma rel_or_rel_of_pairwise {l : List N} (h : l.Pairwise r) {a b : N} (ha : a ∈ l) (hb : b ∈ l) :
    a = b ∨ r a b ∨ r b a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons u l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · exact Or.inl (ha1.trans hb1.symm)
    · exact Or.inr (Or.inl (ha1 ▸ h.1 b hb1))
    · exact Or.inr (Or.inr (hb1 ▸ h.1 a ha1))
    · exact ih h.2 ha1 hb1

/-- **補題 4（分かれ目）。** 同じ端点の 2 本の路で、`l` の要素がすべて `l'` に現れるなら `l = l'`。 -/
lemma IsPath.eq_of_subset (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a) :
    ∀ {l l' : List N} {s t : N}, IsPath V (Cover V r) l s t → IsPath V (Cover V r) l' s t →
      (∀ w ∈ l, w ∈ l') → l = l'
  | [], _, _, _, h, _, _ => h.elim
  | [u], l', s, t, h, h', _ => by
    obtain ⟨rfl, rfl, hu⟩ := h
    exact ((isPath_self tr irr).1 h').1.symm
  | u :: a :: rest, l', s, t, h, h', hsub => by
    obtain ⟨rfl, hc, hp⟩ := h
    have hst : r u t := by
      rcases IsPath.rel_end tr hp with he | h''
      · exact he ▸ hc.2.2.1
      · exact tr _ _ _ hc.2.2.1 h''
    match l', h' with
    | [_], h' => exact (irr _ (h'.1 ▸ h'.2.1 ▸ hst)).elim
    | _ :: a' :: r', h' =>
      obtain ⟨rfl, hc', hp'⟩ := h'
      -- `a` は `l'` に現れ、`u` とは異なるので `a' :: r'` に現れる
      have ha : a ∈ a' :: r' := by
        rcases List.mem_cons.1 (hsub a (List.mem_cons_of_mem _ List.mem_cons_self)) with he | ha
        · exact (irr _ (he ▸ hc.2.2.1)).elim
        · exact ha
      have haa : a' = a := by
        rcases IsPath.mem_rel tr hp' a ha with he | hlt
        · exact he
        · exact (hc.2.2.2 ⟨a', hc'.2.1, hc'.2.2.1, hlt⟩).elim
      subst haa
      have := IsPath.eq_of_subset tr irr hp hp' (fun w hw => by
        rcases List.mem_cons.1 (hsub w (List.mem_cons_of_mem _ hw)) with he | hw'
        · -- `w` は `a` 以下なので `u` と異なる
          rcases IsPath.mem_rel tr hp w hw with he' | hlt
          · exact he' ▸ List.mem_cons_self
          · exact (irr _ (he ▸ tr _ _ _ hc.2.2.1 hlt)).elim
        · exact hw')
      rw [this]

end Path

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {E : α → β → Prop} [DecidableRel E]

/-! ## `P(x,y)` の路の要素 -/

lemma isPath_cover_of_mem_paths {x : α} {y : β} {l : List (Node α β)} (hl : l ∈ paths E x y) :
    IsPath (InK E) (Cover (InK E) Down) l (.el (starX E x)) (.el (starY E y)) := by
  have : IsPath (InK E) (Arc E) l (.el (starX E x)) (.el (starY E y)) := hl
  rwa [arc_eq_cover] at this

/-- `P(x,y)` の路の要素は `x, y` を含む `K_s(B)` の要素（`J(xy)` の要素）。 -/
lemma mem_paths_el {x : α} {y : β} {l : List (Node α β)} (hl : l ∈ paths E x y) {w : Node α β}
    (hw : w ∈ l) : ∃ K, w = .el K ∧ InKs E K ∧ x ∈ K.1 ∧ y ∈ K.2 := by
  have hp := isPath_cover_of_mem_paths hl
  have h1 := IsPath.mem_rel down_trans hp w hw
  have h2 := IsPath.mem_rel_end down_trans hp w hw
  have hV := IsPath.mem_V hp w hw
  match w, h1, h2, hV with
  | .top, h1, _, _ => rcases h1 with h1 | h1 <;> [cases h1; exact h1.elim]
  | .bot, _, h2, _ => rcases h2 with h2 | h2 <;> [cases h2; exact h2.elim]
  | .el K, h1, h2, hV =>
    refine ⟨K, rfl, hV, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [← Node.el.inj h1]; exact Finset.mem_singleton_self x
      · exact h1.2.2 (Finset.mem_singleton_self x)
    · rcases h2 with h2 | h2
      · rw [Node.el.inj h2]; exact Finset.mem_singleton_self y
      · exact h2.2.1 (Finset.mem_singleton_self y)

/-- `mem_paths_el` の組の形。 -/
lemma mem_paths_el' {x : α} {y : β} {l : List (Node α β)} (hl : l ∈ paths E x y) {K : Pair α β}
    (hK : Node.el K ∈ l) : InKs E K ∧ x ∈ K.1 ∧ y ∈ K.2 := by
  obtain ⟨K', he, h1, h2, h3⟩ := mem_paths_el hl hK
  rw [Node.el.inj he]
  exact ⟨h1, h2, h3⟩

/-- 同じ路に乗る 2 要素は等しいか比較可能。 -/
lemma comp_of_mem_path {x : α} {y : β} {l : List (Node α β)} (hl : l ∈ paths E x y)
    {K L : Pair α β} (hK : Node.el K ∈ l) (hL : Node.el L ∈ l) :
    K = L ∨ Lt (Node.el K) (Node.el L) ∨ Lt (Node.el L) (Node.el K) := by
  have hp := isPath_cover_of_mem_paths hl
  rcases rel_or_rel_of_pairwise (IsPath.pairwise down_trans hp) hK hL with h | h | h
  · exact Or.inl (Node.el.inj h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- `K ∈ K_s(B)` が `x` を含むなら `X_x = K` か `K < X_x`。 -/
lemma starX_eq_or_down {K : Pair α β} (hK : InKs E K) {x : α} (hx : x ∈ K.1) :
    (.el (starX E x) : Node α β) = .el K ∨ Down (.el (starX E x)) (.el K) := by
  by_cases h : K = starX E x
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨h, fun y' hy' => mem_starX_snd.2 (inKs_edge hK hx hy'),
      fun x' hx' => by rw [mem_starX_fst.1 hx']; exact hx⟩

/-- `K ∈ K_s(B)` が `y` を含むなら `K = Y_y` か `Y_y < K`。 -/
lemma down_or_eq_starY {K : Pair α β} (hK : InKs E K) {y : β} (hy : y ∈ K.2) :
    (.el K : Node α β) = .el (starY E y) ∨ Down (.el K) (.el (starY E y)) := by
  by_cases h : K = starY E y
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨Ne.symm h, fun y' hy' => by rw [mem_starY_snd.1 hy']; exact hy,
      fun x' hx' => mem_starY_fst.2 (inKs_edge hK hx' hy)⟩

/-- **補題 3。** `K, L ∈ J(xy)` で `K < L` なら、`K` と `L` を両方通る `P(x,y)` の路がある。 -/
theorem exists_path_through_two {K L : Pair α β} (hK : InKs E K) (hL : InKs E L) {x : α} {y : β}
    (_hxK : x ∈ K.1) (hyK : y ∈ K.2) (hxL : x ∈ L.1) (_hyL : y ∈ L.2)
    (hlt : Lt (Node.el K) (Node.el L)) :
    ∃ l ∈ paths E x y, Node.el K ∈ l ∧ Node.el L ∈ l := by
  obtain ⟨l₁, h₁⟩ := exists_isPath (V := InK E) (s := .el (starX E x)) (t := .el L)
    down_trans down_irrefl (Or.inr (Or.inl ⟨x, rfl⟩)) hL (starX_eq_or_down hL hxL)
  obtain ⟨l₂, h₂⟩ := exists_isPath (V := InK E) (s := .el L) (t := .el K)
    down_trans down_irrefl hL hK (Or.inr hlt)
  obtain ⟨l₃, h₃⟩ := exists_isPath (V := InK E) (s := .el K) (t := .el (starY E y))
    down_trans down_irrefl hK (Or.inr (Or.inr ⟨y, rfl⟩)) (down_or_eq_starY hK hyK)
  have h23 := h₂.append h₃
  have hK23 : Node.el K ∈ (l₂ ++ l₃.tail).tail := by
    obtain ⟨l', hl'⟩ := h23.head_eq
    have hmem : Node.el K ∈ l₂ ++ l₃.tail := List.mem_append_left _ h₂.end_mem
    rw [hl'] at hmem ⊢
    rcases List.mem_cons.1 hmem with he | hm
    · exact (hlt.1 (Node.el.inj he)).elim
    · exact hm
  refine ⟨l₁ ++ (l₂ ++ l₃.tail).tail, ?_, List.mem_append_right _ hK23,
    List.mem_append_left _ h₁.end_mem⟩
  show IsPath (InK E) (Arc E) _ _ _
  rw [arc_eq_cover]
  exact h₁.append h23

/-- **補題 1。** `J(xy)` の相異なる比較不能な 2 要素があれば `|P(x,y)| ≥ 2`。 -/
theorem two_le_pathCount_of_incomp {K L : Pair α β} (hK : InKs E K) (hL : InKs E L) {x : α} {y : β}
    (hxK : x ∈ K.1) (hyK : y ∈ K.2) (hxL : x ∈ L.1) (hyL : y ∈ L.2)
    (hinc : ¬ (K = L ∨ Lt (Node.el K) (Node.el L) ∨ Lt (Node.el L) (Node.el K))) :
    2 ≤ pathCount E x y := by
  obtain ⟨lK, hlK, hKl⟩ := exists_path_through hK hxK hyK
  obtain ⟨lL, hlL, hLl⟩ := exists_path_through hL hxL hyL
  have hne : lK ≠ lL := by
    rintro rfl
    exact hinc (comp_of_mem_path hlK hKl hLl)
  have : 1 < pathCount E x y := by
    rw [pathCount, Set.one_lt_ncard_iff (paths_finite x y)]
    exact ⟨lK, lL, hlK, hlL, hne⟩
  omega

/-- 二部クリークは極大二部クリークに含まれる。 -/
theorem exists_maximal {K : Pair α β} (hK : IsBiclique E K) :
    ∃ M, IsMaximal E M ∧ K.1 ⊆ M.1 ∧ K.2 ⊆ M.2 := by
  classical
  let S : Finset (Pair α β) :=
    Finset.univ.filter fun M => IsBiclique E M ∧ K.1 ⊆ M.1 ∧ K.2 ⊆ M.2
  have hS : S.Nonempty := ⟨K, Finset.mem_filter.2 ⟨Finset.mem_univ _, hK, subset_rfl, subset_rfl⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun M => M.1.card + M.2.card) hS
  obtain ⟨-, hMb, h1, h2⟩ := Finset.mem_filter.1 hM
  refine ⟨M, ⟨hMb, fun M' hM' s1 s2 => ?_⟩, h1, h2⟩
  have hle := hmax M' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM', h1.trans s1, h2.trans s2⟩)
  have e1 : M.1 = M'.1 := Finset.eq_of_subset_of_card_le s1 (by
    have := Finset.card_le_card s2; omega)
  have e2 : M.2 = M'.2 := Finset.eq_of_subset_of_card_le s2 (by
    have := Finset.card_le_card s1; omega)
  exact Prod.ext e1.symm e2.symm

end Gm

end BicliqueCover
