import BicliqueCover.Subdivision
import BicliqueCover.Contains

/-!
# 研究速報 第 4 節: 補題 2 の前半、系 1、系 1 の後の注意

帰着の二部グラフは
`B = Edge (Subdiv.subdivArc arc)`（`G0` を向き付けた `arc` の各辺を長さ 3 の路に置き換えた `G` から作る）。

* (A1) `short_cycle_one_domino`: `G0` が向き付けられていれば（`Oriented arc`。単純グラフの向き付け）、
  `B` の長さ 4, 6, 8 の閉路（`x_k ∼ y_k`, `x_k ∼ y_{k+1}` の形で与える）は一つのドミノに含まれる。
  研究速報は「`G` の内周 9 以上」から導くが、ここでは細分の構造から直接示す（下の「証明の筋」）。
* (A2) `subdiv_no_induced_C6_C8`: `B` は長さ 6 の誘導閉路 `C6` も長さ 8 の誘導閉路 `C8` も、
  左右どちら向きでも含まない（`Gm.ContainsEither`）。
* (B) `containsKyo_of_in_out`: `G` が向き付けられ三角形を持たず、頂点 `i` に入る弧 `k → i` と
  出る弧 `i → j` があれば、`B`（一般の `Edge arc`）は 4×4 の反例 `B₀` を誘導部分グラフとして含む
  （`ContainsKyo`）。対応は`a_i, z_i, d_i, a_k ↦ x_1, x_2, x_3, x_4`、
  `e_i, b_j, b_i, c_i ↦ y_1, y_2, y_3, y_4`。
  `subdiv_containsKyo`: 細分 `G` の内点は必ず入る弧と出る弧を持つので、`G0` に辺が 1 本でもあれば
  帰着の `B` は `B₀` を含む。

## 証明の筋（A1）

閉路の辺の集合 `C` について、どのドミノ `u` でも「端点の片方だけが `u` にある辺」の本数は偶数
（`C` の各頂点の次数が 2 なので）。ドミノ間の辺を `G` の弧に写した集合 `A` は、`G` のどの頂点でも
次数が偶数になる（`cycle_edges_intra`）。細分 `G` では内点の次数が 2 なので、`A` は `G0` の弧ごとに
長さ 3 の路を丸ごと含むか含まないかで、`A` が空でなければ、端点での偶数性から相異なる 3 本の弧の路を
含み、`|A| ≥ 9` となる（`even_arcs_eq_empty`）。閉路の長さは 8 以下なので `A = ∅`、すなわち閉路の辺は
すべてドミノ内の辺であり、閉路は一つのドミノに収まる。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Letter

open Classical Subdiv Gm

/-! ## 細分 `G` の偶グラフ（各頂点の次数が偶数の弧の集合）は 9 本以上 -/

section EvenArcs

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

/-- `G0` の弧 `e = (i, j)` を置き換えた長さ 3 の路の弧 `i → (e,0) → (e,1) → j`。 -/
noncomputable def seg (e : Arcs arc) : Finset (V' arc × V' arc) :=
  {(.inl e.1.1, .inr (e, false)), (.inr (e, false), .inr (e, true)), (.inr (e, true), .inl e.1.2)}

/-- 頂点 `w` に接する弧。 -/
noncomputable def inc (A : Finset (V' arc × V' arc)) (w : V' arc) : Finset (V' arc × V' arc) :=
  A.filter fun x => x.1 = w ∨ x.2 = w

/-- 細分の弧はどれかの `seg e` に属する。 -/
lemma mem_seg_of_sarc {x : V' arc × V' arc} (h : sarc arc x.1 x.2) : ∃ e, x ∈ seg e := by
  obtain ⟨u, v⟩ := x
  rcases u with i | ⟨e, b⟩ <;> rcases v with j | ⟨e', b'⟩ <;> simp only [sarc] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨e', by simp [seg]⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨e, by simp [seg]⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨e, by simp [seg]⟩

/-- 偶数で、2 要素の集合に含まれ、一方を含むなら他方も含む。 -/
lemma pair_of_even {S : Finset (V' arc × V' arc)} {p q : V' arc × V' arc} (hpq : p ≠ q)
    (hS : S ⊆ {p, q}) (he : Even S.card) (hp : p ∈ S) : q ∈ S := by
  by_contra hq
  have h1 : S ⊆ {p} := by
    intro x hx
    rcases Finset.mem_insert.1 (hS hx) with rfl | hx'
    · exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton.1 hx'] at hx; exact (hq hx).elim
  have h2 : S = {p} := Finset.Subset.antisymm h1 (Finset.singleton_subset_iff.2 hp)
  rw [h2, Finset.card_singleton] at he
  exact Nat.not_even_one he

variable {A : Finset (V' arc × V' arc)}
  (hA : ∀ x ∈ A, sarc arc x.1 x.2) (hpar : ∀ w, Even (inc A w).card)
include hA hpar

/-- 内点 `(e, 0)` での偶数性: 路の 1 本目と 2 本目は同時に `A` に属する。 -/
lemma seg12 (e : Arcs arc) :
    (.inl e.1.1, .inr (e, false)) ∈ A ↔ (.inr (e, false), .inr (e, true)) ∈ A := by
  have hne : ((.inl e.1.1, .inr (e, false)) : V' arc × V' arc) ≠ (.inr (e, false), .inr (e, true)) := by
    simp
  have hsub : inc A (.inr (e, false)) ⊆
      {(.inl e.1.1, .inr (e, false)), (.inr (e, false), .inr (e, true))} := by
    intro x hx
    simp only [inc, Finset.mem_filter] at hx
    obtain ⟨hxA, hx⟩ := hx
    have hs := hA x hxA
    obtain ⟨u, v⟩ := x
    simp only at hx hs
    rcases hx with rfl | rfl
    · rcases v with j | ⟨e', b'⟩ <;> simp only [sarc] at hs
      · simp at hs
      · obtain ⟨rfl, -, rfl⟩ := hs; simp
    · rcases u with i | ⟨e', b'⟩ <;> simp only [sarc] at hs
      · obtain ⟨-, rfl⟩ := hs; simp
      · simp at hs
  constructor
  · intro h
    have := pair_of_even hne hsub (hpar _) (by simp [inc, h])
    simp only [inc, Finset.mem_filter] at this
    exact this.1
  · intro h
    have := pair_of_even hne.symm (by rw [Finset.pair_comm]; exact hsub) (hpar _)
      (by simp [inc, h])
    simp only [inc, Finset.mem_filter] at this
    exact this.1

/-- 内点 `(e, 1)` での偶数性: 路の 2 本目と 3 本目は同時に `A` に属する。 -/
lemma seg23 (e : Arcs arc) :
    (.inr (e, false), .inr (e, true)) ∈ A ↔ (.inr (e, true), .inl e.1.2) ∈ A := by
  have hne : ((.inr (e, false), .inr (e, true)) : V' arc × V' arc) ≠ (.inr (e, true), .inl e.1.2) := by
    simp
  have hsub : inc A (.inr (e, true)) ⊆
      {(.inr (e, false), .inr (e, true)), (.inr (e, true), .inl e.1.2)} := by
    intro x hx
    simp only [inc, Finset.mem_filter] at hx
    obtain ⟨hxA, hx⟩ := hx
    have hs := hA x hxA
    obtain ⟨u, v⟩ := x
    simp only at hx hs
    rcases hx with rfl | rfl
    · rcases v with j | ⟨e', b'⟩ <;> simp only [sarc] at hs
      · obtain ⟨-, rfl⟩ := hs; simp
      · simp at hs
    · rcases u with i | ⟨e', b'⟩ <;> simp only [sarc] at hs
      · simp at hs
      · obtain ⟨rfl, rfl, -⟩ := hs; simp
  constructor
  · intro h
    have := pair_of_even hne hsub (hpar _) (by simp [inc, h])
    simp only [inc, Finset.mem_filter] at this
    exact this.1
  · intro h
    have := pair_of_even hne.symm (by rw [Finset.pair_comm]; exact hsub) (hpar _)
      (by simp [inc, h])
    simp only [inc, Finset.mem_filter] at this
    exact this.1

/-- `seg e` の弧が 1 本でも `A` にあれば、`seg e ⊆ A`。 -/
lemma seg_subset {e : Arcs arc} {x : V' arc × V' arc} (hx : x ∈ seg e) (hxA : x ∈ A) :
    seg e ⊆ A := by
  have h12 := seg12 hA hpar e
  have h23 := seg23 hA hpar e
  simp only [seg, Finset.mem_insert, Finset.mem_singleton] at hx
  have h2 : (.inr (e, false), .inr (e, true)) ∈ A := by
    rcases hx with rfl | rfl | rfl
    · exact h12.1 hxA
    · exact hxA
    · exact h23.2 hxA
  intro y hy
  simp only [seg, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact h12.2 h2
  · exact h2
  · exact h23.1 h2

omit hA hpar in
/-- `seg e` の弧で `G0` の頂点 `v` に接するものは（`e` がループでなければ）高々 1 本。 -/
lemma seg_inc_unique {e : Arcs arc} (hloop : e.1.1 ≠ e.1.2) {v : Fin n}
    {y p : V' arc × V' arc} (hy : y ∈ seg e) (hp : p ∈ seg e)
    (hyv : y.1 = .inl v ∨ y.2 = .inl v) (hpv : p.1 = .inl v ∨ p.2 = .inl v) : y = p := by
  simp only [seg, Finset.mem_insert, Finset.mem_singleton] at hy hp
  rcases hy with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    simp only [Sum.inl.injEq, reduceCtorEq, or_false, false_or] at hyv hpv ⊢
  · exact (hloop (hyv.trans hpv.symm)).elim
  · exact (hloop (hpv.trans hyv.symm)).elim

/-- `seg e ⊆ A` で、`seg e` の弧 `p` が `G0` の頂点 `v` に接するなら、`v` には `e` 以外の弧 `e'` の路が
接し、`seg e' ⊆ A`。 -/
lemma other_seg (ho : Oriented arc) {e : Arcs arc} (he : seg e ⊆ A) (v : Fin n)
    {p : V' arc × V' arc} (hpseg : p ∈ seg e) (hpv : p.1 = .inl v ∨ p.2 = .inl v) :
    ∃ e', e' ≠ e ∧ seg e' ⊆ A ∧ (e'.1.1 = v ∨ e'.1.2 = v) := by
  have hloop : e.1.1 ≠ e.1.2 := fun h => ho.irrefl _ (h ▸ e.2)
  have hpinc : p ∈ inc A (.inl v) := Finset.mem_filter.2 ⟨he hpseg, hpv⟩
  have h2 : 2 ≤ (inc A (.inl v)).card := by
    obtain ⟨k, hk⟩ := hpar (.inl v)
    have := Finset.card_pos.2 ⟨p, hpinc⟩
    omega
  obtain ⟨y, hy, hyp⟩ := Finset.exists_mem_ne h2 p
  simp only [inc, Finset.mem_filter] at hy
  obtain ⟨hyA, hyv⟩ := hy
  obtain ⟨e', he'⟩ := mem_seg_of_sarc (hA y hyA)
  have htouch : e'.1.1 = v ∨ e'.1.2 = v := by
    simp only [seg, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl <;>
      simp only [Sum.inl.injEq, reduceCtorEq, or_false, false_or] at hyv
    · exact Or.inl hyv
    · exact Or.inr hyv
  refine ⟨e', ?_, seg_subset hA hpar he' hyA, htouch⟩
  rintro rfl
  exact hyp (seg_inc_unique hloop he' hpseg hyv hpv)

omit hA hpar in
/-- `e ≠ e'` なら `seg e` と `seg e'` は交わらない。 -/
lemma seg_disjoint {e e' : Arcs arc} (h : e ≠ e') : Disjoint (seg e) (seg e') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [seg, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl <;> rcases hx' with h' | h' | h' <;> simp_all

omit hA hpar in
lemma seg_card (e : Arcs arc) : (seg e).card = 3 := by
  simp [seg]

/-- **細分 `G` の偶グラフは 9 本以上の弧をもつ（空でなければ）。** -/
theorem even_arcs_eq_empty (ho : Oriented arc) (hcard : A.card ≤ 8) : A = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, hxe⟩ := mem_seg_of_sarc (hA x hx)
  have he := seg_subset hA hpar hxe hx
  obtain ⟨e₁, h₁, hs₁, ht₁⟩ := other_seg hA hpar ho he e.1.1
    (p := (.inl e.1.1, .inr (e, false))) (by simp [seg]) (Or.inl rfl)
  obtain ⟨e₂, h₂, hs₂, ht₂⟩ := other_seg hA hpar ho he e.1.2
    (p := (.inr (e, true), .inl e.1.2)) (by simp [seg]) (Or.inr rfl)
  have hloop : e.1.1 ≠ e.1.2 := fun h => ho.irrefl _ (h ▸ e.2)
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply h₁
    rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
    · exact (hloop (h1.symm.trans h2)).elim
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact (ho.asymm _ _ e.2 (by have := e₁.2; rw [h2, h1] at this; exact this)).elim
    · exact (hloop (h1.symm.trans h2)).elim
  have hsub : seg e ∪ seg e₁ ∪ seg e₂ ⊆ A := Finset.union_subset (Finset.union_subset he hs₁) hs₂
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (seg_disjoint (Ne.symm h₁)),
    seg_card, seg_card, seg_card] at hc
  · omega
  · exact Finset.disjoint_union_left.2 ⟨seg_disjoint (Ne.symm h₂), seg_disjoint h12⟩

end EvenArcs

/-! ## 閉路の辺からドミノ間の辺の偶グラフへ -/

section Cycle

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

lemma ne_cross_iff {T : Type*} [DecidableEq T] (a b c : T) :
    (a ≠ b ∧ (a = c ∨ b = c)) ↔ decide (a = c) ≠ decide (b = c) := by
  by_cases ha : a = c <;> by_cases hb : b = c
  · subst ha; subst hb; simp
  · subst ha; simp [hb, Ne.symm hb]
  · subst hb; simp [ha]
  · simp [ha, hb]

/-- **閉路の辺はすべてドミノ内の辺。** `C` は `B` の辺の集合（左右の頂点の添字の組）で、
どの「左右の 2 色塗り分け」についても、両端の色が異なる辺の本数が偶数（閉路なら成り立つ）、
かつ `|C| ≤ 8` とする。 -/
theorem cycle_edges_intra (ho : Oriented arc) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → Fin (N arc) × LT) (g : κ → Fin (N arc) × RT)
    (hf : Function.Injective f) (hg : Function.Injective g) (C : Finset (ι × κ))
    (hE : ∀ x ∈ C, Edge (subdivArc arc) (f x.1) (g x.2))
    (hpar : ∀ (p : ι → Bool) (q : κ → Bool), Even (C.filter fun x => p x.1 ≠ q x.2).card)
    (hC : C.card ≤ 8) : ∀ x ∈ C, (f x.1).1 = (g x.2).1 := by
  set I := C.filter fun x => (f x.1).1 ≠ (g x.2).1 with hI
  let φ : ι × κ → V' arc × V' arc := fun x => ((σ arc).symm (f x.1).1, (σ arc).symm (g x.2).1)
  have hIedge : ∀ x ∈ I, (f x.1).2 = .a ∧ (g x.2).2 = .b ∧ sarc arc (φ x).1 (φ x).2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hE x hx.1 with h | h
    · exact (hx.2 h.1).elim
    · exact h
  have hinj : Set.InjOn φ I := by
    intro x hx y hy hxy
    obtain ⟨hxa, hxb, -⟩ := hIedge x hx
    obtain ⟨hya, hyb, -⟩ := hIedge y hy
    simp only [φ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hxy
    exact Prod.ext (hf (Prod.ext hxy.1 (hxa.trans hya.symm)))
      (hg (Prod.ext hxy.2 (hxb.trans hyb.symm)))
  set A := I.image φ
  have hA : ∀ y ∈ A, sarc arc y.1 y.2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (hIedge x hx).2.2
  have hpar' : ∀ w, Even (inc A w).card := by
    intro w
    have h1 : inc A w = (I.filter fun x => (φ x).1 = w ∨ (φ x).2 = w).image φ := by
      simp only [inc, A, Finset.filter_image]
    have h2 : (I.filter fun x => (φ x).1 = w ∨ (φ x).2 = w) =
        C.filter fun x => decide ((f x.1).1 = σ arc w) ≠ decide ((g x.2).1 = σ arc w) := by
      ext x
      simp only [hI, φ, Finset.mem_filter, Equiv.symm_apply_eq]
      rw [and_assoc, ne_cross_iff]
    rw [h1, Finset.card_image_of_injOn (hinj.mono (fun x hx => (Finset.mem_filter.1 hx).1)), h2]
    exact hpar (fun k => decide ((f k).1 = σ arc w)) (fun j => decide ((g j).1 = σ arc w))
  have hAc : A.card ≤ 8 :=
    (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hC)
  have hA0 := even_arcs_eq_empty hA hpar' ho hAc
  intro x hx
  by_contra hne
  have : φ x ∈ A := Finset.mem_image_of_mem φ (Finset.mem_filter.2 ⟨hx, hne⟩)
  rw [hA0] at this
  exact Finset.notMem_empty _ this

/-- 長さ `2m` の閉路の辺の添字 `{(k, k), (k, k + 1)}`。 -/
def cycEdges (m : ℕ) [NeZero m] : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun x => x.2 = x.1 ∨ x.2 = x.1 + 1

/-- 閉路では、両端の色が異なる辺の本数は偶数（`m = 2, 3, 4` を計算で確かめる）。 -/
theorem cycEdges_even2 : ∀ (p q : Fin 2 → Bool),
    Even ((cycEdges 2).filter fun x => p x.1 ≠ q x.2).card := by decide
theorem cycEdges_even3 : ∀ (p q : Fin 3 → Bool),
    Even ((cycEdges 3).filter fun x => p x.1 ≠ q x.2).card := by decide
theorem cycEdges_even4 : ∀ (p q : Fin 4 → Bool),
    Even ((cycEdges 4).filter fun x => p x.1 ≠ q x.2).card := by decide

theorem cycEdges_card_le (m : ℕ) [NeZero m] : (cycEdges m).card ≤ 2 * m := by
  have : cycEdges m ⊆ (Finset.univ.image fun k : Fin m => (k, k)) ∪
      (Finset.univ.image fun k : Fin m => (k, k + 1)) := by
    intro x hx
    simp only [cycEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩)
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun k => (k, k))
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun k => (k, k + 1))
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- 巡回的に隣と等しい関数は定数。 -/
lemma const_of_succ {m : ℕ} [NeZero m] {T : Type*} (φ : Fin m → T) (h : ∀ k, φ (k + 1) = φ k) :
    ∀ k, φ k = φ 0 := by
  rintro ⟨t, ht⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have hk : (⟨t + 1, ht⟩ : Fin m) = (⟨t, by omega⟩ : Fin m) + 1 := by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
      exact (Nat.mod_eq_of_lt ht).symm
    rw [hk, h, ih]

/-- **(A1) 補題 2 の前半。** `G0` が向き付けられているとき、帰着の `B`（細分 `G` から作る）の
長さ `2m`（`m = 2, 3, 4`、すなわち長さ 4, 6, 8）の閉路 `x_0 y_1 x_1 y_2 … x_{m-1} y_0 x_0`
（相異なる左頂点 `x_k = f k`、右頂点 `y_k = g k`、辺 `x_k y_k` と `x_k y_{k+1}`）は一つのドミノに含まれる。 -/
theorem short_cycle_one_domino (ho : Oriented arc) (m : ℕ) [NeZero m] (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (f : Fin m → Fin (N arc) × LT) (g : Fin m → Fin (N arc) × RT)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h0 : ∀ k, Edge (subdivArc arc) (f k) (g k))
    (h1 : ∀ k, Edge (subdivArc arc) (f k) (g (k + 1))) :
    ∃ u, ∀ k, (f k).1 = u ∧ (g k).1 = u := by
  have hpar : ∀ (p q : Fin m → Bool), Even ((cycEdges m).filter fun x => p x.1 ≠ q x.2).card := by
    rcases hm with rfl | rfl | rfl
    · exact cycEdges_even2
    · exact cycEdges_even3
    · exact cycEdges_even4
  have hE : ∀ x ∈ cycEdges m, Edge (subdivArc arc) (f x.1) (g x.2) := by
    intro x hx
    simp only [cycEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with h | h <;> rw [h]
    · exact h0 _
    · exact h1 _
  have hc : (cycEdges m).card ≤ 8 := by
    have := cycEdges_card_le m
    omega
  have hin := cycle_edges_intra ho f g hf hg _ hE hpar hc
  have hd : ∀ k, (f k).1 = (g k).1 := fun k =>
    hin (k, k) (by simp [cycEdges])
  have hs : ∀ k, (f k).1 = (g (k + 1)).1 := fun k =>
    hin (k, k + 1) (by simp [cycEdges])
  have hconst := const_of_succ (fun k => (f k).1) (fun k => (hd (k + 1)).trans (hs k).symm)
  exact ⟨(f 0).1, fun k => ⟨hconst k, by rw [← hd]; exact hconst k⟩⟩

end Cycle

/-! ## (A2) 系 1: 長さ 6, 8 の誘導閉路を含まない -/

/-- 長さ 6 の閉路（3×3）: 行 110, 011, 101。 -/
def C6 : Fin 3 → Fin 3 → Bool :=
  ![![true, true, false], ![false, true, true], ![true, false, true]]

/-- 長さ 8 の閉路（4×4）: 行 1100, 0110, 0011, 1001。 -/
def C8 : Fin 4 → Fin 4 → Bool :=
  ![![true, true, false, false], ![false, true, true, false], ![false, false, true, true],
    ![true, false, false, true]]

/-- ドミノ 1 個の中には `C6` が無い（ドミノは辺 7 本、`C6` は 6 本）。どちら向きでも。 -/
theorem dom_no_C6 : ∀ (f : Fin 3 → LT) (g : Fin 3 → RT), ¬ ∀ i j, dom (f i) (g j) = C6 i j := by
  decide

theorem dom_no_C6' : ∀ (f : Fin 3 → RT) (g : Fin 3 → LT), ¬ ∀ i j, dom (g j) (f i) = C6 i j := by
  decide

section A2

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

lemma edge_same (u : Fin (N arc)) (l : LT) (r : RT) :
    Edge (subdivArc arc) (u, l) (u, r) ↔ dom l r = true := by
  simp only [Edge, true_and]
  constructor
  · rintro (h | ⟨-, -, h⟩)
    · exact h
    · exact (sarc_irrefl _ h).elim
  · exact Or.inl

/-- **(A2) 系 1。** 帰着の `B` は、長さ 6 の誘導閉路も長さ 8 の誘導閉路も、左右どちら向きでも
誘導部分グラフとして含まない。 -/
theorem subdiv_no_induced_C6_C8 (ho : Oriented arc) :
    ¬ ContainsEither C6 (Edge (subdivArc arc)) ∧ ¬ ContainsEither C8 (Edge (subdivArc arc)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨f, g, hf, hg, hfg⟩ | ⟨f, g, hf, hg, hfg⟩)
    · obtain ⟨u, hu⟩ := short_cycle_one_domino ho 3 (by decide) f g hf hg
        (fun k => (hfg k k).2 (by revert k; decide))
        (fun k => (hfg k (k + 1)).2 (by revert k; decide))
      apply dom_no_C6 (fun k => (f k).2) (fun k => (g k).2)
      intro i j
      have h := hfg i j
      rw [← Prod.mk.eta (p := f i), ← Prod.mk.eta (p := g j), (hu i).1, (hu j).2,
        edge_same] at h
      cases hc : C6 i j <;> cases hd : dom (f i).2 (g j).2 <;> simp_all
    · -- 転置: 左 `x_k = g (k + 1)`、右 `y_k = f k`
      simp only at hfg
      obtain ⟨u, hu⟩ := short_cycle_one_domino ho 3 (by decide) (fun k => g (k + 1)) f
        (hg.comp (add_left_injective 1)) hf
        (fun k => (hfg k (k + 1)).2 (by revert k; decide))
        (fun k => (hfg (k + 1) (k + 1)).2 (by revert k; decide))
      have hg' : ∀ j, (g j).1 = u := fun j => by
        have := (hu (j - 1)).1; simpa using this
      apply dom_no_C6' (fun k => (f k).2) (fun k => (g k).2)
      intro i j
      have h := hfg i j
      rw [← Prod.mk.eta (p := f i), ← Prod.mk.eta (p := g j), (hu i).2, hg' j,
        edge_same] at h
      cases hc : C6 i j <;> cases hd : dom (g j).2 (f i).2 <;> simp_all
  · rintro (⟨f, g, hf, hg, hfg⟩ | ⟨f, g, hf, hg, hfg⟩)
    · obtain ⟨u, hu⟩ := short_cycle_one_domino ho 4 (by decide) f g hf hg
        (fun k => (hfg k k).2 (by revert k; decide))
        (fun k => (hfg k (k + 1)).2 (by revert k; decide))
      have hinj : Function.Injective fun k => (f k).2 := fun a b h =>
        hf (Prod.ext ((hu a).1.trans (hu b).1.symm) h)
      have := Fintype.card_le_of_injective _ hinj
      exact absurd this (by decide)
    · simp only at hfg
      obtain ⟨u, hu⟩ := short_cycle_one_domino ho 4 (by decide) (fun k => g (k + 1)) f
        (hg.comp (add_left_injective 1)) hf
        (fun k => (hfg k (k + 1)).2 (by revert k; decide))
        (fun k => (hfg (k + 1) (k + 1)).2 (by revert k; decide))
      have hinj : Function.Injective fun k => (g (k + 1)).2 := fun a b h =>
        hg.comp (add_left_injective 1) (Prod.ext ((hu a).1.trans (hu b).1.symm) h)
      have := Fintype.card_le_of_injective _ hinj
      exact absurd this (by decide)

end A2

/-! ## (B) 系 1 の後の注意: 入る弧と出る弧をもつ頂点のまわりに `B₀` -/

section Kyo

open RedundancyTest

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

/-- **(B)** `G` が向き付けられ三角形を持たず、弧 `k → i` と `i → j` があれば、`B = Edge arc` は
4×4 の反例 `B₀` を誘導部分グラフとして含む。対応は `x_1, x_2, x_3, x_4 ↦ a_i, z_i, d_i, a_k`、
`y_1, y_2, y_3, y_4 ↦ e_i, b_j, b_i, c_i`。 -/
theorem containsKyo_of_in_out (ho : Oriented arc) (h3 : NoTriangle arc) {i j k : Fin n}
    (hki : arc k i) (hij : arc i j) : ContainsKyo (Edge arc) := by
  have hik : k ≠ i := fun h => ho.irrefl _ (h ▸ hki)
  have hij' : i ≠ j := fun h => ho.irrefl _ (h ▸ hij)
  have hkj : k ≠ j := fun h => ho.asymm _ _ hij (h ▸ hki)
  have hnkj : ¬ arc k j := fun h => h3 k i j (Or.inl hki) (Or.inl hij) (Or.inr h)
  refine ⟨![(i, .a), (i, .z), (i, .d), (k, .a)], ![(i, .e), (j, .b), (i, .b), (i, .c)],
    ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hik]
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij']
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Edge, dom, Ekyo, Mkyo, hik, hij', hkj, hij, hki, hnkj]

/-- **(B) を帰着全体に。** `G0` に弧 `e` が 1 本でもあれば、`G0` を細分した `G` から作る `B` は
`B₀` を誘導部分グラフとして含む（内点 `(e, 0)` に入る弧と出る弧がある）。 -/
theorem subdiv_containsKyo (ho : Oriented arc) (e : Arcs arc) :
    ContainsKyo (Edge (subdivArc arc)) := by
  refine containsKyo_of_in_out subdiv_oriented (subdiv_noTriangle ho)
    (i := σ arc (.inr (e, false))) (k := σ arc (.inl e.1.1)) (j := σ arc (.inr (e, true)))
    ?_ ?_
  · simp [subdivArc, sarc]
  · simp [subdivArc, sarc]

end Kyo

end Letter

end BicliqueCover
