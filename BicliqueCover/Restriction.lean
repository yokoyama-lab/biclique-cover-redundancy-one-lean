import BicliqueCover.PathLemmas

/-!
# 路重複数 `R` は誘導部分グラフに移っても増えない

* `ncard_isPath_le_of_map`（一般の有向路）: 写像 `ψ` が台を台へ写し、単射で、順序を反映し、
  `s'` から `t'` への路の上で順序を保存するなら、`s'` から `t'` への路の数は `ψ s'` から `ψ t'` への路の数以下。
  路の隣り合う 2 要素の像の間を飽和鎖で埋めた列を対応させる。埋めた要素は `ψ` の像に入らない
  （入れば元の路の被覆関係に反する）ので、像の要素の集合から元の路が決まる。
* `psiR`（右の頂点を消す。`g : β' ↪ β`）: 右の星 `Y'_b` は `Y_{g b}` へ、それ以外の `(A, D)` は
  `(A, g(D) ∪ {y ∉ g(β') | A ⊆ N(y)})` へ。`psiL` は左右を入れ替えたもの。
* `pathCount_le_of_restrict_right` / `_left`: 各辺で `|P'(x, b)| ≤ |P(x, g b)|`。
  辺 `xb` が `B'` で孤立辺（両端の星が一致）のときは `ψ` が左の星を左の星へ写さないので別に扱う。
  片側が空の要素で保存が崩れる件は、保存を「右の星（左の版では左の星）でない要素の下」に限って避ける。
* `R_restrict_right`, `R_restrict_left`, `R_restrict`: `R(B') ≤ R(B)`。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Gm

/-! ## 写像で路を写す（一般の有向路） -/

section PathMap

variable {N' N : Type*} {V' : N' → Prop} {r' : N' → N' → Prop} {V : N → Prop} {r : N → N → Prop}

open Classical in
/-- `a` から `b` への路を 1 本選ぶ（無ければ空列）。 -/
noncomputable def fillPath (V : N → Prop) (r : N → N → Prop) (a b : N) : List N :=
  if h : ∃ l, IsPath V (Cover V r) l a b then Classical.choose h else []

lemma fillPath_spec {a b : N} (h : ∃ l, IsPath V (Cover V r) l a b) :
    IsPath V (Cover V r) (fillPath V r a b) a b := by
  unfold fillPath
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 列の隣り合う 2 要素の像の間を `fillPath` で埋めた列。 -/
noncomputable def pathMap (V : N → Prop) (r : N → N → Prop) (ψ : N' → N) : List N' → List N
  | [] => []
  | [u] => [ψ u]
  | u :: v :: l => fillPath V r (ψ u) (ψ v) ++ (pathMap V r ψ (v :: l)).tail

/-- 写した列は路。 -/
lemma isPath_pathMap [Finite N] (tr' : ∀ a b c, r' a b → r' b c → r' a c)
    (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a)
    (ψ : N' → N) (hV : ∀ u, V' u → V (ψ u)) {s' t' : N'}
    (hpres : ∀ u v, V' u → V' v → (u = s' ∨ r' s' u) → (v = t' ∨ r' v t') → r' u v →
      r (ψ u) (ψ v)) :
    ∀ {l : List N'} {s : N'}, IsPath V' (Cover V' r') l s t' → (s = s' ∨ r' s' s) →
      IsPath V (Cover V r) (pathMap V r ψ l) (ψ s) (ψ t')
  | [], _, h, _ => h.elim
  | [u], s, h, _ => by
    obtain ⟨hus, hut, hu⟩ := h
    subst hus hut
    simp only [pathMap]
    exact ⟨rfl, rfl, hV _ hu⟩
  | u :: v :: l, s, h, hs => by
    obtain ⟨hus, hc, hp⟩ := h
    subst hus
    have hv : v = s' ∨ r' s' v := by
      rcases hs with rfl | hs
      · exact Or.inr hc.2.2.1
      · exact Or.inr (tr' _ _ _ hs hc.2.2.1)
    have h1 : IsPath V (Cover V r) (fillPath V r (ψ u) (ψ v)) (ψ u) (ψ v) :=
      fillPath_spec (exists_isPath tr irr (hV _ hc.1) (hV _ hc.2.1)
        (Or.inr (hpres _ _ hc.1 hc.2.1 hs (IsPath.rel_end tr' hp) hc.2.2.1)))
    simp only [pathMap]
    exact h1.append (isPath_pathMap tr' tr irr ψ hV hpres hp hv)

/-- 元の路の要素の像は、写した列に現れる。 -/
lemma mem_pathMap_of_mem [Finite N] (tr' : ∀ a b c, r' a b → r' b c → r' a c)
    (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a)
    (ψ : N' → N) (hV : ∀ u, V' u → V (ψ u)) {s' t' : N'}
    (hpres : ∀ u v, V' u → V' v → (u = s' ∨ r' s' u) → (v = t' ∨ r' v t') → r' u v →
      r (ψ u) (ψ v)) :
    ∀ {l : List N'} {s : N'}, IsPath V' (Cover V' r') l s t' → (s = s' ∨ r' s' s) →
      ∀ w ∈ l, ψ w ∈ pathMap V r ψ l
  | [], _, h, _ => h.elim
  | [u], _, _, _ => by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    simp only [pathMap, List.mem_singleton]
  | u :: v :: l, s, h, hs => by
    intro w hw
    obtain ⟨hus, hc, hp⟩ := h
    subst hus
    have hv : v = s' ∨ r' s' v := by
      rcases hs with rfl | hs
      · exact Or.inr hc.2.2.1
      · exact Or.inr (tr' _ _ _ hs hc.2.2.1)
    have h1 : IsPath V (Cover V r) (fillPath V r (ψ u) (ψ v)) (ψ u) (ψ v) :=
      fillPath_spec (exists_isPath tr irr (hV _ hc.1) (hV _ hc.2.1)
        (Or.inr (hpres _ _ hc.1 hc.2.1 hs (IsPath.rel_end tr' hp) hc.2.2.1)))
    have h2 := isPath_pathMap tr' tr irr ψ hV hpres hp hv
    obtain ⟨rest, hrest⟩ := h2.head_eq
    simp only [pathMap]
    rw [hrest, List.tail_cons]
    rcases List.mem_cons.1 hw with rfl | hw
    · exact List.mem_append_left _ h1.start_mem
    · have hm := mem_pathMap_of_mem tr' tr irr ψ hV hpres hp hv w hw
      rw [hrest] at hm
      rcases List.mem_cons.1 hm with he | he
      · rw [he]; exact List.mem_append_left _ h1.end_mem
      · exact List.mem_append_right _ he

/-- 写した列に現れる像は、元の路の要素の像に限る（埋めた要素は像に入らない）。 -/
lemma mem_of_mem_pathMap [Finite N] (tr' : ∀ a b c, r' a b → r' b c → r' a c)
    (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a)
    (ψ : N' → N) (hV : ∀ u, V' u → V (ψ u)) (hinj : ∀ u v, V' u → V' v → ψ u = ψ v → u = v)
    (hrefl : ∀ u v, V' u → V' v → r (ψ u) (ψ v) → r' u v) {s' t' : N'}
    (hpres : ∀ u v, V' u → V' v → (u = s' ∨ r' s' u) → (v = t' ∨ r' v t') → r' u v →
      r (ψ u) (ψ v)) :
    ∀ {l : List N'} {s : N'}, IsPath V' (Cover V' r') l s t' → (s = s' ∨ r' s' s) →
      ∀ w, V' w → ψ w ∈ pathMap V r ψ l → w ∈ l
  | [], _, h, _ => h.elim
  | [u], _, h, _ => by
    intro w hw hm
    simp only [pathMap, List.mem_singleton] at hm
    rw [hinj _ _ hw h.2.2 hm]
    exact List.mem_singleton_self _
  | u :: v :: l, s, h, hs => by
    intro w hw hm
    obtain ⟨hus, hc, hp⟩ := h
    subst hus
    have hv : v = s' ∨ r' s' v := by
      rcases hs with rfl | hs
      · exact Or.inr hc.2.2.1
      · exact Or.inr (tr' _ _ _ hs hc.2.2.1)
    have h1 : IsPath V (Cover V r) (fillPath V r (ψ u) (ψ v)) (ψ u) (ψ v) :=
      fillPath_spec (exists_isPath tr irr (hV _ hc.1) (hV _ hc.2.1)
        (Or.inr (hpres _ _ hc.1 hc.2.1 hs (IsPath.rel_end tr' hp) hc.2.2.1)))
    simp only [pathMap] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases IsPath.mem_rel tr h1 _ hm with he | hlt
      · rw [hinj _ _ hw hc.1 he.symm]
        exact List.mem_cons_self
      · rcases IsPath.mem_rel_end tr h1 _ hm with he' | hlt'
        · rw [hinj _ _ hw hc.2.1 he']
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact (hc.2.2.2 ⟨w, hw, hrefl _ _ hc.1 hw hlt, hrefl _ _ hw hc.2.1 hlt'⟩).elim
    · exact List.mem_cons_of_mem _
        (mem_of_mem_pathMap tr' tr irr ψ hV hinj hrefl hpres hp hv w hw (List.mem_of_mem_tail hm))

/-- **路の数の比較（一般形）。** -/
theorem ncard_isPath_le_of_map [Finite N] (tr' : ∀ a b c, r' a b → r' b c → r' a c)
    (irr' : ∀ a, ¬ r' a a) (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a)
    (ψ : N' → N) (hV : ∀ u, V' u → V (ψ u)) (hinj : ∀ u v, V' u → V' v → ψ u = ψ v → u = v)
    (hrefl : ∀ u v, V' u → V' v → r (ψ u) (ψ v) → r' u v) {s' t' : N'}
    (hpres : ∀ u v, V' u → V' v → (u = s' ∨ r' s' u) → (v = t' ∨ r' v t') → r' u v →
      r (ψ u) (ψ v)) :
    {l | IsPath V' (Cover V' r') l s' t'}.ncard ≤
      {l | IsPath V (Cover V r) l (ψ s') (ψ t')}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (pathMap V r ψ)
    (fun l hl => isPath_pathMap tr' tr irr ψ hV hpres hl (Or.inl rfl)) ?_
    (finite_isPath tr irr _ _)
  intro l₁ h₁ l₂ h₂ he
  refine IsPath.eq_of_subset tr' irr' h₁ h₂ fun w hw => ?_
  have hm := mem_pathMap_of_mem tr' tr irr ψ hV hpres h₁ (Or.inl rfl) w hw
  rw [he] at hm
  exact mem_of_mem_pathMap tr' tr irr ψ hV hinj hrefl hpres h₂ (Or.inl rfl) w
    (IsPath.mem_V h₁ w hw) hm

end PathMap

/-! ## `|P(x,∗)| − d(x)` を辺ごとの超過の和で書く -/

section Excess

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `|P(x,∗)| − d(x) = Σ_{y ∈ N(x)} (|P(x,y)| − 1)`（各辺で `|P(x,y)| ≥ 1` なので切り捨ては起きない）。 -/
lemma excessX_eq (E : α → β → Prop) [DecidableRel E] (x : α) :
    (pathsFrom E x).ncard - degX E x =
      ∑ y ∈ Finset.univ.filter (E x), (pathCount E x y - 1) := by
  rw [ncard_pathsFrom x (fun y => paths_finite x y)]
  have h2 : ∑ y ∈ Finset.univ.filter (E x), pathCount E x y = ∑ y, pathCount E x y := by
    refine Finset.sum_filter_of_ne fun y _ h => ?_
    by_contra hxy
    exact h (by rw [pathCount, paths_eq_empty hxy, Set.ncard_empty])
  have h3 : ∑ y ∈ Finset.univ.filter (E x), (pathCount E x y - 1) + degX E x =
      ∑ y ∈ Finset.univ.filter (E x), pathCount E x y := by
    rw [degX, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := one_le_pathCount (E := E) (Finset.mem_filter.1 hy).2
    omega
  omega

/-- 右頂点版: `|P(∗,y)| − d(y) = Σ_{x ∈ N(y)} (|P(x,y)| − 1)`。 -/
lemma excessY_eq (E : α → β → Prop) [DecidableRel E] (y : β) :
    (pathsTo E y).ncard - degY E y =
      ∑ x ∈ Finset.univ.filter (fun x => E x y), (pathCount E x y - 1) := by
  rw [ncard_pathsTo y (fun x => paths_finite x y)]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => E x y), pathCount E x y =
      ∑ x, pathCount E x y := by
    refine Finset.sum_filter_of_ne fun x _ h => ?_
    by_contra hxy
    exact h (by rw [pathCount, paths_eq_empty hxy, Set.ncard_empty])
  have h3 : ∑ x ∈ Finset.univ.filter (fun x => E x y), (pathCount E x y - 1) + degY E y =
      ∑ x ∈ Finset.univ.filter (fun x => E x y), pathCount E x y := by
    rw [degY, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := one_le_pathCount (E := E) (Finset.mem_filter.1 hx).2
    omega
  omega

lemma excessX_le_R (E : α → β → Prop) [DecidableRel E] (x : α) :
    (pathsFrom E x).ncard - degX E x ≤ R E :=
  le_trans (Finset.le_sup (f := fun x => (pathsFrom E x).ncard - degX E x) (Finset.mem_univ x))
    (le_max_left _ _)

lemma excessY_le_R (E : α → β → Prop) [DecidableRel E] (y : β) :
    (pathsTo E y).ncard - degY E y ≤ R E :=
  le_trans (Finset.le_sup (f := fun y => (pathsTo E y).ncard - degY E y) (Finset.mem_univ y))
    (le_max_right _ _)

end Excess

/-! ## 右の頂点を消す -/

section Right

variable {α β β' : Type*} [Fintype α] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq β]
  [DecidableEq β'] {E : α → β → Prop} [DecidableRel E] {E' : α → β' → Prop} [DecidableRel E']
  {g : β' ↪ β}

variable (E g) in
/-- 消した右頂点のうち、`A` の全員と隣接するもの。 -/
def extR (A : Finset α) : Finset β :=
  Finset.univ.filter fun y => (∀ b, g b ≠ y) ∧ ∀ x ∈ A, E x y

variable (E E' g) in
/-- 写像 ψ（組の上）。右の星 `Y'_b` は `(N(g b), {g b})`、それ以外は `(A, g(D) ∪ extR A)`。 -/
def psiR (K : Pair α β') : Pair α β :=
  (K.1, K.2.map g ∪ if ∃ b, K = starY E' b then ∅ else extR E g K.1)

variable (E E' g) in
/-- 写像 ψ（`K(B')` の上。`⊤, ⊥` はそのまま）。 -/
def psiRN : Node α β' → Node α β
  | .top => .top
  | .bot => .bot
  | .el K => .el (psiR E E' g K)

lemma map_mem_psiR_snd {K : Pair α β'} {b : β'} : g b ∈ (psiR E E' g K).2 ↔ b ∈ K.2 := by
  constructor
  · intro h
    change g b ∈ K.2.map g ∪ (if ∃ b, K = starY E' b then ∅ else extR E g K.1) at h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨b', hb', he⟩ := Finset.mem_map.1 h
      rwa [← g.injective he]
    · split_ifs at h with hs
      · simp at h
      · exact absurd (Finset.mem_filter.1 h).2.1 (fun h' => h' b rfl)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem g h)

lemma psiR_injective : Function.Injective (psiR E E' g) := by
  intro K L h
  have h1 : (psiR E E' g K).1 = (psiR E E' g L).1 := congrArg Prod.fst h
  refine Prod.ext h1 (Finset.ext fun b => ?_)
  rw [← map_mem_psiR_snd (E := E) (E' := E') (g := g) (K := K), h, map_mem_psiR_snd]

lemma psiRN_injective : Function.Injective (psiRN E E' g) := by
  intro u v h
  cases u <;> cases v <;>
    first
    | rfl
    | exact congrArg Node.el (psiR_injective (Node.el.inj h))
    | cases h

lemma psiR_of_not {K : Pair α β'} (h : ¬ ∃ b, K = starY E' b) :
    psiR E E' g K = (K.1, K.2.map g ∪ extR E g K.1) := by
  simp only [psiR, if_neg h]

lemma psiR_starY (hE : ∀ x b, E' x b ↔ E x (g b)) (b : β') :
    psiR E E' g (starY E' b) = starY E (g b) := by
  have hs : ∃ b', starY E' b = starY E' b' := ⟨b, rfl⟩
  simp only [psiR, if_pos hs, Finset.union_empty]
  refine Prod.ext ?_ ?_
  · ext x
    simp [starY, hE]
  · simp [starY]

lemma psiR_starX (hE : ∀ x b, E' x b ↔ E x (g b)) (x : α)
    (h : ¬ ∃ b, starX E' x = starY E' b) : psiR E E' g (starX E' x) = starX E x := by
  rw [psiR_of_not h]
  refine Prod.ext rfl ?_
  ext y
  simp only [starX, extR, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, forall_eq]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨-, hy⟩)
    · exact (hE x b).1 hb
    · exact hy
  · intro hy
    by_cases hr : ∃ b, g b = y
    · obtain ⟨b, rfl⟩ := hr
      exact Or.inl ⟨b, (hE x b).2 hy, rfl⟩
    · exact Or.inr ⟨fun b hb => hr ⟨b, hb⟩, hy⟩

lemma isMaximal_psiR (hE : ∀ x b, E' x b ↔ E x (g b)) {K : Pair α β'} (hK : IsMaximal E' K) :
    IsMaximal E (K.1, K.2.map g ∪ extR E g K.1) := by
  obtain ⟨⟨hA, hD, hAD⟩, hmax⟩ := hK
  have hbic : IsBiclique E (K.1, K.2.map g ∪ extR E g K.1) := by
    refine ⟨hA, (hD.map (f := g)).mono Finset.subset_union_left, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      exact (hE x b).1 (hAD x hx b hb)
    · exact (Finset.mem_filter.1 hy).2.2 x hx
  refine ⟨hbic, fun M hM h1 h2 => ?_⟩
  have hsub : ∀ b ∈ K.2, g b ∈ M.2 := fun b hb =>
    h2 (Finset.mem_union_left _ (Finset.mem_map_of_mem g hb))
  -- `M` を `B'` に引き戻す
  have hM' : IsBiclique E' (M.1, Finset.univ.filter fun b => g b ∈ M.2) := by
    obtain ⟨b, hb⟩ := hD
    refine ⟨hM.1, ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub b hb⟩⟩, fun x hx b' hb' => ?_⟩
    exact (hE x b').2 (hM.2.2 x hx _ (Finset.mem_filter.1 hb').2)
  have heq := hmax _ hM' h1 (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub b hb⟩)
  have hM1 : M.1 = K.1 := congrArg Prod.fst heq
  have hM2 : ∀ b, g b ∈ M.2 → b ∈ K.2 := fun b hb => by
    rw [← heq]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  refine Prod.ext hM1 (Finset.Subset.antisymm (fun y hy => ?_) h2)
  by_cases hr : ∃ b, g b = y
  · obtain ⟨b, rfl⟩ := hr
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem g (hM2 b hy))
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun b hb => hr ⟨b, hb⟩, fun x hx => hM.2.2 x (h1 hx) y hy⟩)

lemma inK_psiRN (hE : ∀ x b, E' x b ↔ E x (g b)) {u : Node α β'} (hu : InK E' u) :
    InK E (psiRN E E' g u) := by
  cases u with
  | top => trivial
  | bot => trivial
  | el K =>
    show InKs E (psiR E E' g K)
    by_cases hs : ∃ b, K = starY E' b
    · obtain ⟨b, rfl⟩ := hs
      rw [psiR_starY hE]
      exact Or.inr (Or.inr ⟨_, rfl⟩)
    · rcases (hu : InKs E' K) with hK | ⟨x, rfl⟩ | ⟨b, rfl⟩
      · rw [psiR_of_not hs]
        exact Or.inl (isMaximal_psiR hE hK)
      · rw [psiR_starX hE x hs]
        exact Or.inr (Or.inl ⟨x, rfl⟩)
      · exact (hs ⟨b, rfl⟩).elim

/-- ψ は順序を反映する（無条件）。 -/
lemma lt_of_lt_psiRN {u v : Node α β'} (h : Lt (psiRN E E' g u) (psiRN E E' g v)) : Lt u v := by
  cases u with
  | top => cases v <;> exact False.elim h
  | bot =>
    cases v with
    | top => trivial
    | bot => exact False.elim h
    | el L => trivial
  | el K =>
    cases v with
    | top => trivial
    | bot => exact False.elim h
    | el L =>
      obtain ⟨hne, h2, h1⟩ := h
      exact ⟨fun he => hne (by rw [he]),
        fun b hb => map_mem_psiR_snd.1 (h2 (map_mem_psiR_snd.2 hb)), h1⟩

/-- ψ は順序を保存する（上の要素が右の星でないとき）。 -/
lemma psiRN_lt {u v : Node α β'} (hu : ∀ b, u ≠ .el (starY E' b)) (h : Lt v u) :
    Lt (psiRN E E' g v) (psiRN E E' g u) := by
  cases v with
  | top => cases u <;> exact False.elim h
  | bot =>
    cases u with
    | top => trivial
    | bot => exact False.elim h
    | el L => trivial
  | el K =>
    cases u with
    | top => trivial
    | bot => exact False.elim h
    | el L =>
      obtain ⟨hne, h2, h1⟩ := h
      have hL : ¬ ∃ b, L = starY E' b := fun ⟨b, hb⟩ => hu b (by rw [hb])
      refine ⟨fun he => hne (psiR_injective he), ?_, h1⟩
      show (psiR E E' g K).2 ⊆ (psiR E E' g L).2
      rw [psiR_of_not hL]
      intro y hy
      change y ∈ K.2.map g ∪ (if ∃ b, K = starY E' b then ∅ else extR E g K.1) at hy
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
        exact Finset.mem_union_left _ (Finset.mem_map_of_mem g (h2 hb))
      · split_ifs at hy
        · simp at hy
        · obtain ⟨-, hr, hall⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, fun x hx => hall x (h1 hx)⟩)

/-- 路の上（`Y'_b` 以上）では ψ は順序を保存する。 -/
lemma psiRN_pres {b : β'} {u v : Node α β'}
    (hv : v = .el (starY E' b) ∨ Down v (.el (starY E' b))) (huv : Down u v) :
    Down (psiRN E E' g u) (psiRN E E' g v) := by
  refine psiRN_lt (fun b' hb' => ?_) huv
  have h : Lt (.el (starY E' b) : Node α β') u := by
    rcases hv with rfl | hv
    · exact huv
    · exact lt_trans _ _ _ hv huv
  subst hb'
  obtain ⟨hne, h2, -⟩ := h
  have hb : b ∈ (starY E' b').2 := h2 (Finset.mem_singleton_self b)
  rw [mem_starY_snd.1 hb] at hne
  exact hne rfl

/-- **主補題（右の頂点）。** 各辺で `|P'(x, b)| ≤ |P(x, g b)|`。 -/
theorem pathCount_le_of_restrict_right (hE : ∀ x b, E' x b ↔ E x (g b)) (x : α) (b : β') :
    pathCount E' x b ≤ pathCount E x (g b) := by
  by_cases hxb : E' x b
  swap
  · rw [pathCount, paths_eq_empty hxb, Set.ncard_empty]
    exact Nat.zero_le _
  by_cases hst : ∃ b', starX E' x = starY E' b'
  · -- 孤立辺: 路は長さ 0 の 1 本
    obtain ⟨b', hb'⟩ := hst
    have hbb : b = b' := by
      have : b ∈ (starX E' x).2 := mem_starX_snd.2 hxb
      rw [hb'] at this
      exact mem_starY_snd.1 this
    subst hbb
    rw [pathCount, paths_eq_of_star_eq hb', Set.ncard_singleton]
    exact one_le_pathCount ((hE x b).1 hxb)
  · have e1 : psiRN E E' g (.el (starX E' x)) = .el (starX E x) :=
      congrArg Node.el (psiR_starX hE x hst)
    have e2 : psiRN E E' g (.el (starY E' b)) = .el (starY E (g b)) :=
      congrArg Node.el (psiR_starY hE b)
    have key := ncard_isPath_le_of_map (V' := InK E') (r' := Down) (V := InK E) (r := Down)
      down_trans down_irrefl down_trans down_irrefl (psiRN E E' g)
      (fun _ hu => inK_psiRN hE hu) (fun _ _ _ _ he => psiRN_injective he)
      (fun _ _ _ _ h => lt_of_lt_psiRN h)
      (s' := .el (starX E' x)) (t' := .el (starY E' b))
      (fun _ _ _ _ _ hv huv => psiRN_pres hv huv)
    rw [e1, e2] at key
    simpa only [pathCount, paths, arc_eq_cover] using key

/-- **制限（右の頂点）。** `E' x b ↔ E x (g b)` なら `R(B') ≤ R(B)`。 -/
theorem R_le_of_restrict_right (hE : ∀ x b, E' x b ↔ E x (g b)) : R E' ≤ R E := by
  apply max_le
  · apply Finset.sup_le
    intro x _
    rw [excessX_eq]
    calc ∑ b ∈ Finset.univ.filter (E' x), (pathCount E' x b - 1)
        ≤ ∑ b ∈ Finset.univ.filter (E' x), (pathCount E x (g b) - 1) :=
          Finset.sum_le_sum fun b _ =>
            Nat.sub_le_sub_right (pathCount_le_of_restrict_right hE x b) 1
      _ = ∑ y ∈ (Finset.univ.filter (E' x)).map g, (pathCount E x y - 1) :=
          (Finset.sum_map _ g (fun y => pathCount E x y - 1)).symm
      _ ≤ ∑ y ∈ Finset.univ.filter (E x), (pathCount E x y - 1) := by
          refine Finset.sum_le_sum_of_subset fun y hy => ?_
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hE x b).1 (Finset.mem_filter.1 hb).2⟩
      _ = (pathsFrom E x).ncard - degX E x := (excessX_eq E x).symm
      _ ≤ R E := excessX_le_R E x
  · apply Finset.sup_le
    intro b _
    have hdeg : degY E' b = degY E (g b) := by
      unfold degY
      congr 1
      ext x
      simp [hE]
    have hsum : (pathsTo E' b).ncard ≤ (pathsTo E (g b)).ncard := by
      rw [ncard_pathsTo b (fun x => paths_finite x b),
        ncard_pathsTo (g b) (fun x => paths_finite x (g b))]
      exact Finset.sum_le_sum fun x _ => pathCount_le_of_restrict_right hE x b
    rw [hdeg]
    exact (Nat.sub_le_sub_right hsum _).trans (excessY_le_R E (g b))

end Right

/-! ## 左の頂点を消す（右の版の左右を入れ替えたもの） -/

section Left

variable {α α' β : Type*} [Fintype α] [Fintype α'] [Fintype β] [DecidableEq α] [DecidableEq α']
  [DecidableEq β] {E : α → β → Prop} [DecidableRel E] {E' : α' → β → Prop} [DecidableRel E']
  {f : α' ↪ α}

variable (E f) in
/-- 消した左頂点のうち、`D` の全員と隣接するもの。 -/
def extL (D : Finset β) : Finset α :=
  Finset.univ.filter fun x => (∀ a, f a ≠ x) ∧ ∀ y ∈ D, E x y

variable (E E' f) in
/-- 左の版の ψ（組の上）。左の星 `X'_a` は `({f a}, N(f a))`、それ以外は `(f(A) ∪ extL D, D)`。 -/
def psiL (K : Pair α' β) : Pair α β :=
  (K.1.map f ∪ if ∃ a, K = starX E' a then ∅ else extL E f K.2, K.2)

variable (E E' f) in
/-- 左の版の ψ（`K(B')` の上）。 -/
def psiLN : Node α' β → Node α β
  | .top => .top
  | .bot => .bot
  | .el K => .el (psiL E E' f K)

lemma map_mem_psiL_fst {K : Pair α' β} {a : α'} : f a ∈ (psiL E E' f K).1 ↔ a ∈ K.1 := by
  constructor
  · intro h
    change f a ∈ K.1.map f ∪ (if ∃ a, K = starX E' a then ∅ else extL E f K.2) at h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a', ha', he⟩ := Finset.mem_map.1 h
      rwa [← f.injective he]
    · split_ifs at h with hs
      · simp at h
      · exact absurd (Finset.mem_filter.1 h).2.1 (fun h' => h' a rfl)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem f h)

lemma psiL_injective : Function.Injective (psiL E E' f) := by
  intro K L h
  have h2 : (psiL E E' f K).2 = (psiL E E' f L).2 := congrArg Prod.snd h
  refine Prod.ext (Finset.ext fun a => ?_) h2
  rw [← map_mem_psiL_fst (E := E) (E' := E') (f := f) (K := K), h, map_mem_psiL_fst]

lemma psiLN_injective : Function.Injective (psiLN E E' f) := by
  intro u v h
  cases u <;> cases v <;>
    first
    | rfl
    | exact congrArg Node.el (psiL_injective (Node.el.inj h))
    | cases h

lemma psiL_of_not {K : Pair α' β} (h : ¬ ∃ a, K = starX E' a) :
    psiL E E' f K = (K.1.map f ∪ extL E f K.2, K.2) := by
  simp only [psiL, if_neg h]

lemma psiL_starX (hE : ∀ a y, E' a y ↔ E (f a) y) (a : α') :
    psiL E E' f (starX E' a) = starX E (f a) := by
  have hs : ∃ a', starX E' a = starX E' a' := ⟨a, rfl⟩
  simp only [psiL, if_pos hs, Finset.union_empty]
  refine Prod.ext ?_ ?_
  · simp [starX]
  · ext y
    simp [starX, hE]

lemma psiL_starY (hE : ∀ a y, E' a y ↔ E (f a) y) (y : β)
    (h : ¬ ∃ a, starY E' y = starX E' a) : psiL E E' f (starY E' y) = starY E y := by
  rw [psiL_of_not h]
  refine Prod.ext ?_ rfl
  ext x
  simp only [starY, extL, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, forall_eq]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨-, hx⟩)
    · exact (hE a y).1 ha
    · exact hx
  · intro hx
    by_cases hr : ∃ a, f a = x
    · obtain ⟨a, rfl⟩ := hr
      exact Or.inl ⟨a, (hE a y).2 hx, rfl⟩
    · exact Or.inr ⟨fun a ha => hr ⟨a, ha⟩, hx⟩

lemma isMaximal_psiL (hE : ∀ a y, E' a y ↔ E (f a) y) {K : Pair α' β} (hK : IsMaximal E' K) :
    IsMaximal E (K.1.map f ∪ extL E f K.2, K.2) := by
  obtain ⟨⟨hA, hD, hAD⟩, hmax⟩ := hK
  have hbic : IsBiclique E (K.1.map f ∪ extL E f K.2, K.2) := by
    refine ⟨(hA.map (f := f)).mono Finset.subset_union_left, hD, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      exact (hE a y).1 (hAD a ha y hy)
    · exact (Finset.mem_filter.1 hx).2.2 y hy
  refine ⟨hbic, fun M hM h1 h2 => ?_⟩
  have hsub : ∀ a ∈ K.1, f a ∈ M.1 := fun a ha =>
    h1 (Finset.mem_union_left _ (Finset.mem_map_of_mem f ha))
  -- `M` を `B'` に引き戻す
  have hM' : IsBiclique E' (Finset.univ.filter fun a => f a ∈ M.1, M.2) := by
    obtain ⟨a, ha⟩ := hA
    refine ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub a ha⟩⟩, hM.2.1, fun a' ha' y hy => ?_⟩
    exact (hE a' y).2 (hM.2.2 _ (Finset.mem_filter.1 ha').2 y hy)
  have heq := hmax _ hM' (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub a ha⟩) h2
  have hM2 : M.2 = K.2 := congrArg Prod.snd heq
  have hM1 : ∀ a, f a ∈ M.1 → a ∈ K.1 := fun a ha => by
    rw [← heq]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  refine Prod.ext (Finset.Subset.antisymm (fun x hx => ?_) h1) hM2
  by_cases hr : ∃ a, f a = x
  · obtain ⟨a, rfl⟩ := hr
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem f (hM1 a hx))
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun a ha => hr ⟨a, ha⟩, fun y hy => hM.2.2 x hx y (h2 hy)⟩)

lemma inK_psiLN (hE : ∀ a y, E' a y ↔ E (f a) y) {u : Node α' β} (hu : InK E' u) :
    InK E (psiLN E E' f u) := by
  cases u with
  | top => trivial
  | bot => trivial
  | el K =>
    show InKs E (psiL E E' f K)
    by_cases hs : ∃ a, K = starX E' a
    · obtain ⟨a, rfl⟩ := hs
      rw [psiL_starX hE]
      exact Or.inr (Or.inl ⟨_, rfl⟩)
    · rcases (hu : InKs E' K) with hK | ⟨a, rfl⟩ | ⟨y, rfl⟩
      · rw [psiL_of_not hs]
        exact Or.inl (isMaximal_psiL hE hK)
      · exact (hs ⟨a, rfl⟩).elim
      · rw [psiL_starY hE y hs]
        exact Or.inr (Or.inr ⟨y, rfl⟩)

/-- 左の版の ψ は順序を反映する（無条件）。 -/
lemma lt_of_lt_psiLN {u v : Node α' β} (h : Lt (psiLN E E' f u) (psiLN E E' f v)) : Lt u v := by
  cases u with
  | top => cases v <;> exact False.elim h
  | bot =>
    cases v with
    | top => trivial
    | bot => exact False.elim h
    | el L => trivial
  | el K =>
    cases v with
    | top => trivial
    | bot => exact False.elim h
    | el L =>
      obtain ⟨hne, h2, h1⟩ := h
      exact ⟨fun he => hne (by rw [he]), h2,
        fun a ha => map_mem_psiL_fst.1 (h1 (map_mem_psiL_fst.2 ha))⟩

/-- 左の版の ψ は順序を保存する（下の要素が左の星でないとき）。 -/
lemma psiLN_lt {u v : Node α' β} (hv : ∀ a, v ≠ .el (starX E' a)) (h : Lt v u) :
    Lt (psiLN E E' f v) (psiLN E E' f u) := by
  cases v with
  | top => cases u <;> exact False.elim h
  | bot =>
    cases u with
    | top => trivial
    | bot => exact False.elim h
    | el L => trivial
  | el K =>
    cases u with
    | top => trivial
    | bot => exact False.elim h
    | el L =>
      obtain ⟨hne, h2, h1⟩ := h
      have hK : ¬ ∃ a, K = starX E' a := fun ⟨a, ha⟩ => hv a (by rw [ha])
      refine ⟨fun he => hne (psiL_injective he), h2, ?_⟩
      show (psiL E E' f L).1 ⊆ (psiL E E' f K).1
      rw [psiL_of_not hK]
      intro x hx
      change x ∈ L.1.map f ∪ (if ∃ a, L = starX E' a then ∅ else extL E f L.2) at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_union_left _ (Finset.mem_map_of_mem f (h1 ha))
      · split_ifs at hx
        · simp at hx
        · obtain ⟨-, hr, hall⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, fun y hy => hall y (h2 hy)⟩)

/-- 路の上（`X'_a` 以下）では左の版の ψ は順序を保存する。 -/
lemma psiLN_pres {a : α'} {u v : Node α' β}
    (hu : u = .el (starX E' a) ∨ Down (.el (starX E' a)) u) (huv : Down u v) :
    Down (psiLN E E' f u) (psiLN E E' f v) := by
  refine psiLN_lt (fun a' ha' => ?_) huv
  have h : Lt v (.el (starX E' a) : Node α' β) := by
    rcases hu with rfl | hu
    · exact huv
    · exact lt_trans _ _ _ huv hu
  subst ha'
  obtain ⟨hne, -, h1⟩ := h
  have ha : a ∈ (starX E' a').1 := h1 (Finset.mem_singleton_self a)
  rw [mem_starX_fst.1 ha] at hne
  exact hne rfl

/-- **主補題（左の頂点）。** 各辺で `|P'(a, y)| ≤ |P(f a, y)|`。 -/
theorem pathCount_le_of_restrict_left (hE : ∀ a y, E' a y ↔ E (f a) y) (a : α') (y : β) :
    pathCount E' a y ≤ pathCount E (f a) y := by
  by_cases hay : E' a y
  swap
  · rw [pathCount, paths_eq_empty hay, Set.ncard_empty]
    exact Nat.zero_le _
  by_cases hst : ∃ a', starY E' y = starX E' a'
  · -- 孤立辺: 路は長さ 0 の 1 本
    obtain ⟨a', ha'⟩ := hst
    have haa : a = a' := by
      have : a ∈ (starY E' y).1 := mem_starY_fst.2 hay
      rw [ha'] at this
      exact mem_starX_fst.1 this
    subst haa
    rw [pathCount, paths_eq_of_star_eq ha'.symm, Set.ncard_singleton]
    exact one_le_pathCount ((hE a y).1 hay)
  · have e1 : psiLN E E' f (.el (starX E' a)) = .el (starX E (f a)) :=
      congrArg Node.el (psiL_starX hE a)
    have e2 : psiLN E E' f (.el (starY E' y)) = .el (starY E y) :=
      congrArg Node.el (psiL_starY hE y hst)
    have key := ncard_isPath_le_of_map (V' := InK E') (r' := Down) (V := InK E) (r := Down)
      down_trans down_irrefl down_trans down_irrefl (psiLN E E' f)
      (fun _ hu => inK_psiLN hE hu) (fun _ _ _ _ he => psiLN_injective he)
      (fun _ _ _ _ h => lt_of_lt_psiLN h)
      (s' := .el (starX E' a)) (t' := .el (starY E' y))
      (fun _ _ _ _ hu _ huv => psiLN_pres hu huv)
    rw [e1, e2] at key
    simpa only [pathCount, paths, arc_eq_cover] using key

/-- **制限（左の頂点）。** `E' a y ↔ E (f a) y` なら `R(B') ≤ R(B)`。 -/
theorem R_le_of_restrict_left (hE : ∀ a y, E' a y ↔ E (f a) y) : R E' ≤ R E := by
  apply max_le
  · apply Finset.sup_le
    intro a _
    have hdeg : degX E' a = degX E (f a) := by
      unfold degX
      congr 1
      ext y
      simp [hE]
    have hsum : (pathsFrom E' a).ncard ≤ (pathsFrom E (f a)).ncard := by
      rw [ncard_pathsFrom a (fun y => paths_finite a y),
        ncard_pathsFrom (f a) (fun y => paths_finite (f a) y)]
      exact Finset.sum_le_sum fun y _ => pathCount_le_of_restrict_left hE a y
    rw [hdeg]
    exact (Nat.sub_le_sub_right hsum _).trans (excessX_le_R E (f a))
  · apply Finset.sup_le
    intro y _
    rw [excessY_eq]
    calc ∑ a ∈ Finset.univ.filter (fun a => E' a y), (pathCount E' a y - 1)
        ≤ ∑ a ∈ Finset.univ.filter (fun a => E' a y), (pathCount E (f a) y - 1) :=
          Finset.sum_le_sum fun a _ =>
            Nat.sub_le_sub_right (pathCount_le_of_restrict_left hE a y) 1
      _ = ∑ x ∈ (Finset.univ.filter (fun a => E' a y)).map f, (pathCount E x y - 1) :=
          (Finset.sum_map _ f (fun x => pathCount E x y - 1)).symm
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => E x y), (pathCount E x y - 1) := by
          refine Finset.sum_le_sum_of_subset fun x hx => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hE a y).1 (Finset.mem_filter.1 ha).2⟩
      _ = (pathsTo E y).ncard - degY E y := (excessY_eq E y).symm
      _ ≤ R E := excessY_le_R E y

end Left

/-! ## 誘導部分グラフ -/

section Induced

variable {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α]
  [DecidableEq α'] [DecidableEq β] [DecidableEq β']

/-- **制限（右）。** 右の頂点を埋め込み `g` の像に制限しても `R` は増えない。 -/
theorem R_restrict_right (E : α → β → Prop) [DecidableRel E] (g : β' ↪ β) :
    R (fun x b => E x (g b)) ≤ R E :=
  R_le_of_restrict_right (g := g) fun _ _ => Iff.rfl

/-- **制限（左）。** 左の頂点を埋め込み `f` の像に制限しても `R` は増えない。 -/
theorem R_restrict_left (E : α → β → Prop) [DecidableRel E] (f : α' ↪ α) :
    R (fun a y => E (f a) y) ≤ R E :=
  R_le_of_restrict_left (f := f) fun _ _ => Iff.rfl

/-- **誘導部分グラフ。** 誘導部分グラフ（左右とも埋め込みの像に制限）で `R` は増えない。 -/
theorem R_restrict (E : α → β → Prop) [DecidableRel E] (f : α' ↪ α) (g : β' ↪ β) :
    R (fun a b => E (f a) (g b)) ≤ R E :=
  (R_restrict_right (fun a y => E (f a) y) g).trans (R_restrict_left E f)

end Induced

end Gm

end BicliqueCover
