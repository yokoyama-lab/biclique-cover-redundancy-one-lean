import BicliqueCover.RedundancyTest

/-!
# カットと被覆: 大月・平田 2015 の Theorem 4 の反例と、`R(B) = 0` の場合

原文（大月・平田, IEICE Trans. Inf. & Syst. E98-D(3), 2015）との対応:

* p.499: `C ⊆ K(B) \ {⊤, ⊥}` が `Gm(B)` の**カット** ⇔ すべての `i, j` について、
  `X_i` から `Y_j` への任意の有向路が `C` の要素を 1 つ以上含む（`IsCut`）。
  路は端点 `X_i`, `Y_j` を含めて判定する（原文は `{X_1, …, X_{n_x}}` をカットと呼んでいる）。
* p.499 Lemma 1: `P(i, j) ≠ ∅ ⇔ (x_i, y_j) ∈ E_B`。⇒ は `Redundancy.lean` の `paths_eq_empty`。
  ⇐ をここで示す（`paths_nonempty`）。
* p.500 Theorem 4: 「`R(B) ≤ 1` なら任意の二部クリーク被覆はカット」。この形式化の `R`・`IsCut` のもとで、
  `R(B) = 1` かつ `K_s(B)` の要素からなる大きさ 3 の被覆（2 個以下の族は被覆でない）がカットでない例がある
  （4×4 の反例 `kyo_not_cut`）。ここでは `R(B) = 0` の場合を示す（`isCut_of_R_eq_zero`）。
  `R(B) = 1` でも被覆がカットになる例はある（ドミノ 1 個 `domino_cut`）。

被覆 `F` は `K_s(B)` の要素からなる族とする（原文の「任意の二部クリーク被覆」より狭い）。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Gm

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

variable (E : α → β → Prop) [DecidableRel E]

/-- 族 `F` が `B` の全辺を被覆する。 -/
def Covers (F : Finset (Pair α β)) : Prop := ∀ x y, E x y → ∃ K ∈ F, x ∈ K.1 ∧ y ∈ K.2

/-- 原文 p.499 のカット: `F ⊆ K(B) \ {⊤, ⊥}`（ここでは `K_s(B)`）で、
すべての `X_i` から `Y_j` への路が `F` の要素を含む。 -/
def IsCut (F : Finset (Pair α β)) : Prop :=
  (∀ K ∈ F, InKs E K) ∧ ∀ x y, ∀ l ∈ paths E x y, ∃ K ∈ F, Node.el K ∈ l

instance (F : Finset (Pair α β)) : Decidable (Covers E F) := by unfold Covers; infer_instance

end Gm

namespace Gm

/-! ## 有向路の一般の補題（連結・存在・有限性） -/

section Path

variable {N : Type*} {V : N → Prop} {r : N → N → Prop}

lemma IsPath.head_eq : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → ∃ l', l = s :: l'
  | [], _, _, h => h.elim
  | [_], _, _, h => ⟨[], by rw [h.1]⟩
  | _ :: v :: l, _, _, h => ⟨v :: l, congrArg (· :: v :: l) h.1⟩

lemma IsPath.start_mem {l : List N} {s t : N} (h : IsPath V (Cover V r) l s t) : s ∈ l := by
  obtain ⟨l', rfl⟩ := h.head_eq
  exact List.mem_cons_self

lemma IsPath.end_mem : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → t ∈ l
  | [], _, _, h => h.elim
  | [_], _, _, h => by rw [h.2.1]; exact List.mem_singleton_self _
  | _ :: _ :: _, _, _, h => List.mem_cons_of_mem _ (IsPath.end_mem h.2.2)

/-- 路の連結。 -/
lemma IsPath.append : ∀ {l₁ l₂ : List N} {s m t : N}, IsPath V (Cover V r) l₁ s m →
    IsPath V (Cover V r) l₂ m t → IsPath V (Cover V r) (l₁ ++ l₂.tail) s t
  | [], _, _, _, _, h, _ => h.elim
  | [u], l₂, s, m, t, h₁, h₂ => by
    obtain ⟨l', rfl⟩ := h₂.head_eq
    obtain ⟨rfl, rfl, -⟩ := h₁
    simpa using h₂
  | u :: v :: l, l₂, s, m, t, h₁, h₂ => by
    obtain ⟨rfl, hc, hp⟩ := h₁
    exact ⟨rfl, hc, IsPath.append hp h₂⟩


/-- 路の要素は始点と等しいか、始点より `r` で後ろにある。 -/
lemma IsPath.mem_rel (tr : ∀ a b c, r a b → r b c → r a c) : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t →
    ∀ w ∈ l, s = w ∨ r s w
  | [], _, _, h => h.elim
  | [_], _, _, h => by
    intro w hw
    rw [List.mem_singleton] at hw
    exact Or.inl (hw ▸ h.1).symm
  | _ :: _ :: _, _, _, h => by
    obtain ⟨rfl, hc, hp⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Or.inl rfl
    · rcases IsPath.mem_rel tr hp w hw with rfl | h'
      · exact Or.inr hc.2.2.1
      · exact Or.inr (tr _ _ _ hc.2.2.1 h')

/-- 路の頂点の列は `r` について狭義に単調。 -/
lemma IsPath.pairwise (tr : ∀ a b c, r a b → r b c → r a c) : ∀ {l : List N} {s t : N}, IsPath V (Cover V r) l s t → l.Pairwise r
  | [], _, _, h => h.elim
  | [_], _, _, _ => List.pairwise_singleton _ _
  | _ :: _ :: _, _, _, h => by
    obtain ⟨rfl, hc, hp⟩ := h
    refine List.Pairwise.cons (fun w hw => ?_) (IsPath.pairwise tr hp)
    rcases IsPath.mem_rel tr hp w hw with rfl | h'
    · exact hc.2.2.1
    · exact tr _ _ _ hc.2.2.1 h'

lemma IsPath.nodup (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a) {l : List N} {s t : N} (h : IsPath V (Cover V r) l s t) : l.Nodup :=
  (IsPath.pairwise tr h).imp fun hr he => by subst he; exact irr _ hr

/-- 有限な台の上では、2 点間の路の集合は有限（路は重複のない列）。 -/
lemma finite_isPath (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a) [Finite N] (s t : N) : {l | IsPath V (Cover V r) l s t}.Finite := by
  classical
  haveI := Fintype.ofFinite N
  exact (List.finite_length_le N (Fintype.card N)).subset fun l hl =>
    (IsPath.nodup tr irr hl).length_le_card

/-- **路の存在（飽和鎖）。** 有限な台の上で、`s = t` か `r s t` なら `s` から `t` への路がある。
証明は `s` と `t` に厳密に挟まる要素の個数についての強帰納法。 -/
lemma exists_isPath (tr : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬ r a a) [Finite N] {s t : N} (hs : V s) (ht : V t) (hst : s = t ∨ r s t) :
    ∃ l, IsPath V (Cover V r) l s t := by
  suffices H : ∀ n, ∀ s t, V s → V t → r s t → {w | V w ∧ r s w ∧ r w t}.ncard = n →
      ∃ l, IsPath V (Cover V r) l s t by
    rcases hst with rfl | hst
    · exact ⟨[s], rfl, rfl, hs⟩
    · exact H _ s t hs ht hst rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hs ht hst hn
    by_cases hm : ∃ w, V w ∧ r s w ∧ r w t
    · obtain ⟨w, hw, hsw, hwt⟩ := hm
      have lt1 : {u | V u ∧ r s u ∧ r u w}.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard (ssubset_of_subset_not_subset (fun u ⟨hu, h1, h2⟩ =>
          ⟨hu, h1, tr _ _ _ h2 hwt⟩) (fun hsub => irr w (hsub ⟨hw, hsw, hwt⟩).2.2))
      have lt2 : {u | V u ∧ r w u ∧ r u t}.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard (ssubset_of_subset_not_subset (fun u ⟨hu, h1, h2⟩ =>
          ⟨hu, tr _ _ _ hsw h1, h2⟩) (fun hsub => irr w (hsub ⟨hw, hsw, hwt⟩).2.1))
      obtain ⟨l₁, h₁⟩ := ih _ lt1 s w hs hw hsw rfl
      obtain ⟨l₂, h₂⟩ := ih _ lt2 w t hw ht hwt rfl
      exact ⟨_, h₁.append h₂⟩
    · exact ⟨[s, t], rfl, ⟨hs, ht, hst, hm⟩, rfl, rfl, ht⟩

end Path

/-! ## `Gm(B)` での路の存在と有限性 -/

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {E : α → β → Prop} [DecidableRel E]

/-- **一般の飽和鎖。** `Gm(B)` の要素 `u, v` で `v < u` なら、`u` から `v` への `Arc` の列（路）がある。 -/
theorem exists_path_of_lt {u v : Node α β} (hu : InK E u) (hv : InK E v) (h : Lt v u) :
    ∃ l, IsPath (InK E) (Arc E) l u v := by
  rw [arc_eq_cover]
  exact exists_isPath down_trans down_irrefl hu hv (Or.inr h)

/-- `P(i, j)` は（どの `i, j` でも）有限。 -/
theorem paths_finite (x : α) (y : β) : (paths E x y).Finite := by
  unfold paths
  rw [arc_eq_cover]
  exact finite_isPath down_trans down_irrefl _ _

/-- `K_s(B)` の要素 `K` について `X_K × Y_K ⊆ E`（孤立点の星 `({x}, ∅)` も含めて成り立つ）。 -/
lemma inKs_edge {K : Pair α β} (hK : InKs E K) {x : α} {y : β} (hx : x ∈ K.1) (hy : y ∈ K.2) :
    E x y := by
  rcases hK with hK | ⟨x', rfl⟩ | ⟨y', rfl⟩
  · exact hK.1.2.2 x hx y hy
  · rw [mem_starX_fst.1 hx]; exact mem_starX_snd.1 hy
  · rw [mem_starY_snd.1 hy]; exact mem_starY_fst.1 hx

/-- **区間の任意の要素を通る路。** `K ∈ K_s(B)` が `x` と `y` を両方含む（`Y_y ⪯ K ⪯ X_x`）なら、
`K` を通る `X_x` から `Y_y` への路がある。 -/
theorem exists_path_through {K : Pair α β} (hK : InKs E K) {x : α} {y : β} (hx : x ∈ K.1)
    (hy : y ∈ K.2) : ∃ l ∈ paths E x y, Node.el K ∈ l := by
  have h1 : (.el (starX E x) : Node α β) = .el K ∨ Down (.el (starX E x)) (.el K) := by
    by_cases h : K = starX E x
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨h, fun y' hy' => mem_starX_snd.2 (inKs_edge hK hx hy'),
        fun x' hx' => by rw [mem_starX_fst.1 hx']; exact hx⟩
  have h2 : (.el K : Node α β) = .el (starY E y) ∨ Down (.el K) (.el (starY E y)) := by
    by_cases h : K = starY E y
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨Ne.symm h, fun y' hy' => by rw [mem_starY_snd.1 hy']; exact hy,
        fun x' hx' => mem_starY_fst.2 (inKs_edge hK hx' hy)⟩
  obtain ⟨l₁, h₁⟩ := exists_isPath (V := InK E) (s := .el (starX E x)) (t := .el K)
    down_trans down_irrefl (Or.inr (Or.inl ⟨x, rfl⟩)) hK h1
  obtain ⟨l₂, h₂⟩ := exists_isPath (V := InK E) (s := .el K) (t := .el (starY E y))
    down_trans down_irrefl hK (Or.inr (Or.inr ⟨y, rfl⟩)) h2
  refine ⟨l₁ ++ l₂.tail, ?_, List.mem_append_left _ h₁.end_mem⟩
  show IsPath (InK E) (Arc E) _ _ _
  rw [arc_eq_cover]
  exact h₁.append h₂

/-- **原文 Lemma 1 の (⇐)**: 辺 `xy` があれば `P(i, j) ≠ ∅`。 -/
theorem paths_nonempty {x : α} {y : β} (hxy : E x y) : (paths E x y).Nonempty := by
  obtain ⟨l, hl, -⟩ := exists_path_through (E := E) (Or.inr (Or.inl ⟨x, rfl⟩))
    (Finset.mem_singleton_self x) (mem_starX_snd.2 hxy)
  exact ⟨l, hl⟩

theorem one_le_pathCount {x : α} {y : β} (hxy : E x y) : 1 ≤ pathCount E x y :=
  (Set.ncard_pos (paths_finite x y)).2 (paths_nonempty hxy)

/-! ## 路が一意な辺はどの被覆でも切られる -/

/-- **核。** 辺 `xy` の路が高々 1 本なら、`xy` を覆う `K ∈ F` はその路に乗る。 -/
theorem cut_path_of_subsingleton {F : Finset (Pair α β)} (hF : ∀ K ∈ F, InKs E K)
    (hcov : Covers E F) {x : α} {y : β} (hsub : (paths E x y).Subsingleton) {l : List (Node α β)}
    (hl : l ∈ paths E x y) : ∃ K ∈ F, Node.el K ∈ l := by
  have hxy : E x y := by
    by_contra h
    rw [paths_eq_empty h] at hl
    exact hl
  obtain ⟨K, hKF, hx, hy⟩ := hcov x y hxy
  obtain ⟨l', hl', hK⟩ := exists_path_through (hF K hKF) hx hy
  exact ⟨K, hKF, by rw [hsub hl hl']; exact hK⟩

/-! ## `R(B)` から各辺の路の数を抑える -/

/-- `Σ_{y ∈ N(x)} (|P(x, y)| − 1) ≤ R(B)`。 -/
theorem sum_excess_le (x : α) :
    ∑ y ∈ Finset.univ.filter (E x), (pathCount E x y - 1) ≤ R E := by
  have h1 : (pathsFrom E x).ncard - degX E x ≤ R E :=
    le_trans (Finset.le_sup (f := fun x => (pathsFrom E x).ncard - degX E x)
      (Finset.mem_univ x)) (le_max_left _ _)
  rw [ncard_pathsFrom x (fun y => paths_finite x y)] at h1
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

/-- `R(B) = 0` なら、どの `i, j` でも路は高々 1 本。 -/
theorem paths_subsingleton_of_R_eq_zero (hR : R E = 0) (x : α) (y : β) :
    (paths E x y).Subsingleton := by
  by_cases hxy : E x y
  · have h := sum_excess_le (E := E) x
    rw [hR, Nat.le_zero, Finset.sum_eq_zero_iff] at h
    have h1 := h y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hxy⟩)
    have h2 : (paths E x y).ncard ≤ 1 := by
      have : pathCount E x y = (paths E x y).ncard := rfl
      omega
    intro a ha b hb
    exact (Set.ncard_le_one (paths_finite x y)).1 h2 a ha b hb
  · rw [paths_eq_empty hxy]
    exact Set.subsingleton_empty

/-! ## (A) 定理 4 の `R(B) = 0` 版 -/

/-- **定理 4（`R(B) = 0` の場合）。** `R(B) = 0` なら、`K_s(B)` の要素からなる被覆はカット。 -/
theorem isCut_of_R_eq_zero (hR : R E = 0) {F : Finset (Pair α β)} (hF : ∀ K ∈ F, InKs E K)
    (hcov : Covers E F) : IsCut E F :=
  ⟨hF, fun x y _ hl => cut_path_of_subsingleton hF hcov (paths_subsingleton_of_R_eq_zero hR x y) hl⟩

end Gm

/-! ## 検算（具体例） -/

namespace Theorem4Test

open BicliqueCover BicliqueCover.Gm BicliqueCover.RedundancyTest

/-! ### 4×4 の反例（`R = 1`）: 大きさ 3 の最小被覆がカットでない -/

/-- 被覆 `{X_1, K, Y_3}`（原文・解説の 1 始まりの番号。Lean では 0 始まり）。 -/
def coverKyo : Finset (Pair (Fin 4) (Fin 4)) :=
  {({0}, {1, 2, 3}), ({1, 2}, {0, 3}), ({0, 1, 3}, {2})}

theorem coverKyo_eq : coverKyo = {starX Ekyo 0, ({1, 2}, {0, 3}), starY Ekyo 2} := by
  decide +kernel

theorem coverKyo_sub : ∀ K ∈ coverKyo, K ∈ ksKyo := by decide +kernel

theorem coverKyo_ks : ∀ K ∈ coverKyo, InKs Ekyo K := fun K hK => (kyo_ks K).2 (coverKyo_sub K hK)

theorem coverKyo_covers : Covers Ekyo coverKyo := by decide +kernel

/-- 最小性: `K_s(B)` の要素 2 個以下の族は被覆にならない。 -/
theorem kyo_no_cover_pair : ∀ K₁ ∈ ksKyo, ∀ K₂ ∈ ksKyo, ¬ Covers Ekyo {K₁, K₂} := by
  decide +kernel

/-- 路 `X_2 → L → Y_4`（0 始まりで `x = 1`, `y = 3`, `L = ({0,1},{2,3})`）。 -/
def pathKyo : List (Node (Fin 4) (Fin 4)) :=
  [.el (starX Ekyo 1), .el ({0, 1}, {2, 3}), .el (starY Ekyo 3)]

theorem pathKyo_mem : pathKyo ∈ paths Ekyo 1 3 := by
  have hxy : Ekyo 1 3 := by decide +kernel
  have hne : starX Ekyo 1 ≠ starY Ekyo 3 := by decide +kernel
  have hm : (({0, 1}, {2, 3}) : Pair (Fin 4) (Fin 4)) ∈ midsOf Ekyo ksKyo 1 3 := by decide +kernel
  rw [paths_eq_of_antichain hxy hne (antichain_of_ok kyo_ks kyo_ok hxy)]
  exact Or.inr ⟨.el ({0, 1}, {2, 3}), (mid_iff_mem kyo_ks 1 3 _).2 ⟨_, hm, rfl⟩, rfl⟩

/-- 路 `X_2 → L → Y_4` は被覆 `{X_1, K, Y_3}` の要素を含まない。 -/
theorem pathKyo_avoids : ∀ K ∈ coverKyo, Node.el K ∉ pathKyo := by
  have h : ∀ K ∈ coverKyo, ¬ (K = starX Ekyo 1 ∨ K = ({0, 1}, {2, 3}) ∨ K = starY Ekyo 3) := by
    decide +kernel
  intro K hK hl
  simp only [pathKyo, List.mem_cons, Node.el.injEq, List.not_mem_nil, or_false] at hl
  exact h K hK hl

/-- **対照**: `R = 1` では最小被覆がカットにならない。定理 4 の仮定 `R = 0` は `R ≤ 1` に緩められない。 -/
theorem kyo_not_cut : R Ekyo = 1 ∧ Covers Ekyo coverKyo ∧ ¬ IsCut Ekyo coverKyo := by
  refine ⟨kyo_R, coverKyo_covers, fun h => ?_⟩
  obtain ⟨K, hK, hl⟩ := h.2 1 3 pathKyo pathKyo_mem
  exact pathKyo_avoids K hK hl

/-- 最小被覆 `{X_1, K, Y_3}` に `X_2` を加えるとカットになる（大きさ 4）。 -/
theorem kyo_cut_union : IsCut Ekyo (coverKyo ∪ {starX Ekyo 1}) := by
  have hsub : ∀ K ∈ coverKyo ∪ {starX Ekyo 1}, K ∈ ksKyo := by decide +kernel
  have hne : ∀ x y, Ekyo x y → starX Ekyo x ≠ starY Ekyo y := by decide +kernel
  have hmeet : ∀ x y, Ekyo x y → starX Ekyo x ∈ coverKyo ∪ {starX Ekyo 1} ∨
      starY Ekyo y ∈ coverKyo ∪ {starX Ekyo 1} ∨
      ((midsOf Ekyo ksKyo x y).Nonempty ∧
        ∀ K ∈ midsOf Ekyo ksKyo x y, K ∈ coverKyo ∪ {starX Ekyo 1}) := by decide +kernel
  refine ⟨fun K hK => (kyo_ks K).2 (hsub K hK), fun x y l hl => ?_⟩
  have hxy : Ekyo x y := by
    by_contra h
    rw [paths_eq_empty h] at hl
    exact hl
  rw [paths_eq_of_antichain hxy (hne x y hxy) (antichain_of_ok kyo_ks kyo_ok hxy)] at hl
  rcases hmeet x y hxy with h | h | ⟨hex, hall⟩
  · refine ⟨_, h, ?_⟩
    rcases hl with ⟨rfl, -⟩ | ⟨m, -, rfl⟩ <;> simp
  · refine ⟨_, h, ?_⟩
    rcases hl with ⟨rfl, -⟩ | ⟨m, -, rfl⟩ <;> simp
  · rcases hl with ⟨-, hno⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨K, hK⟩ := hex
      exact (hno ⟨.el K, (mid_iff_mem kyo_ks x y _).2 ⟨K, hK, rfl⟩⟩).elim
    · obtain ⟨K, hK, rfl⟩ := (mid_iff_mem kyo_ks x y m).1 hm
      exact ⟨K, hall K hK, by simp⟩

/-! ### ドミノ 1 個（`R = 1`）: 被覆 `{K_0, L_0}` はカットになる（反例と対になる例） -/

/-- ドミノ 1 個では、`R = 1` でも大きさ 2 の被覆 `{K_0, L_0}` がカット。
（どの辺にも両端の星の間に `K_0` か `L_0` が挟まり、路はすべてそれを通る。） -/
theorem domino_cut : R (Edge noArc) = 1 ∧ Covers (Edge noArc) {bicK 0, bicL 0} ∧
    IsCut (Edge noArc) {bicK 0, bicL 0} := by
  have hsubF : ∀ K ∈ ({bicK 0, bicL 0} : Finset (Pair (Fin 1 × LT) (Fin 1 × RT))),
      K ∈ ksDomino := by decide +kernel
  have hne : ∀ x y, Edge noArc x y → starX (Edge noArc) x ≠ starY (Edge noArc) y := by
    decide +kernel
  have hmid : ∀ x y, Edge noArc x y → ∀ K ∈ midsOf (Edge noArc) ksDomino x y,
      K ∈ ({bicK 0, bicL 0} : Finset (Pair (Fin 1 × LT) (Fin 1 × RT))) := by decide +kernel
  have hex : ∀ x y, Edge noArc x y → (midsOf (Edge noArc) ksDomino x y).Nonempty := by
    decide +kernel
  refine ⟨domino_R, by decide +kernel, fun K hK => (domino_ks K).2 (hsubF K hK),
    fun x y l hl => ?_⟩
  have hxy : Edge noArc x y := by
    by_contra h
    rw [paths_eq_empty h] at hl
    exact hl
  rw [paths_eq_of_antichain hxy (hne x y hxy) (antichain_of_ok domino_ks domino_ok hxy)] at hl
  rcases hl with ⟨-, hno⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨K, hK⟩ := hex x y hxy
    exact (hno ⟨.el K, (mid_iff_mem domino_ks x y _).2 ⟨K, hK, rfl⟩⟩).elim
  · obtain ⟨K, hK, rfl⟩ := (mid_iff_mem domino_ks x y m).1 hm
    exact ⟨K, hmid x y hxy K hK, by simp⟩

/-! ### `K_{2,2}`（`R = 0`）: 定理 4 の `R = 0` 版が空虚でないことの確認 -/

def E22 (_ _ : Fin 2) : Prop := True

instance : DecidableRel E22 := fun _ _ => isTrue trivial

def ks22 : Finset (Pair (Fin 2) (Fin 2)) :=
  {({0, 1}, {0, 1}), ({0}, {0, 1}), ({1}, {0, 1}), ({0, 1}, {0}), ({0, 1}, {1})}

theorem k22_ks : ∀ K, InKs E22 K ↔ K ∈ ks22 := by decide +kernel

theorem k22_ok : AntichainOK E22 ks22 := by decide +kernel

theorem k22_R : R E22 = 0 := by
  rw [R_eq_Rcomp k22_ks k22_ok]
  decide +kernel

/-- `R = 0` なので、1 個の二部クリーク `K_{2,2}` からなる被覆はカット（`isCut_of_R_eq_zero` の適用）。 -/
theorem k22_cut : IsCut E22 {({0, 1}, {0, 1})} :=
  isCut_of_R_eq_zero k22_R (fun K hK => (k22_ks K).2 (by rw [Finset.mem_singleton.1 hK]; decide))
    (by decide +kernel)

end Theorem4Test

end BicliqueCover
