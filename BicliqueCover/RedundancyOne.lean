import BicliqueCover.Redundancy
import BicliqueCover.Structure
import BicliqueCover.Example

/-!
# 帰着のグラフ `B` の冗長パラメータは 1（研究速報 定理 2 の `R(B) = 1`）

`G`（向き付け `arc`）が長さ 3・4 の閉路を持たないとき、`B = Edge arc` の
修正ガロア束 `Gm(B)`（大月・平田 2015 の原文の定義、`BicliqueCover.Gm`）で

* 星から星への路の数 `|P(i, j)|` は、非辺で 0、中心辺 `z_i c_i` で 2、他の辺で 1
  （`pathCount_domino`）、
* したがって `R_x(B) = R_y(B) = R(B) = 1`（`R_eq_one`。`G` が頂点を 1 個以上持つとき）。

方針: 路の内点は両側 2 頂点以上の極大二部クリーク（`Gm.mid_el`）なので
`big_biclique_in_domino` により `K_i` か `L_i`。両者は比較不能なので路は長さ 2 以下。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

open LT RT Gm

variable {n : ℕ} {arc : Fin n → Fin n → Prop} [DecidableRel (Edge arc)]

lemma bicK_isBiclique (i : Fin n) : Gm.IsBiclique (Edge arc) (bicK i) := by
  refine ⟨⟨(i, .a), by simp [bicK]⟩, ⟨(i, .b), by simp [bicK]⟩, ?_⟩
  intro l hl r hr
  simp only [bicK, Finset.mem_insert, Finset.mem_singleton] at hl hr
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp [Edge, dom]

lemma bicL_isBiclique (i : Fin n) : Gm.IsBiclique (Edge arc) (bicL i) := by
  refine ⟨⟨(i, .d), by simp [bicL]⟩, ⟨(i, .e), by simp [bicL]⟩, ?_⟩
  intro l hl r hr
  simp only [bicL, Finset.mem_insert, Finset.mem_singleton] at hl hr
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp [Edge, dom]

/-- `K_i` は極大二部クリーク。 -/
lemma bicK_isMaximal (i : Fin n) : IsMaximal (Edge arc) (bicK i) := by
  refine ⟨bicK_isBiclique i, ?_⟩
  rintro ⟨A, D⟩ ⟨-, -, hB⟩ hA hD
  simp only at hA hD hB
  have ha : (i, LT.a) ∈ A := hA (by simp [bicK])
  have hz : (i, LT.z) ∈ A := hA (by simp [bicK])
  have hb : (i, RT.b) ∈ D := hD (by simp [bicK])
  have hc : (i, RT.c) ∈ D := hD (by simp [bicK])
  refine Prod.ext (Finset.Subset.antisymm ?_ hA) (Finset.Subset.antisymm ?_ hD)
  · rintro ⟨j, x⟩ hl
    have e1 := hB _ hl _ hb
    have e2 := hB _ hl _ hc
    simp only [Edge] at e1 e2
    rcases e2 with ⟨rfl, -⟩ | ⟨-, h, -⟩
    · cases x
      · simp [bicK]
      · rcases e1 with ⟨-, h⟩ | ⟨h, -⟩ <;> simp [dom] at h
      · simp [bicK]
    · cases h
  · rintro ⟨j, y⟩ hr
    have e1 := hB _ ha _ hr
    have e2 := hB _ hz _ hr
    simp only [Edge] at e1 e2
    rcases e2 with ⟨rfl, -⟩ | ⟨h, -, -⟩
    · cases y
      · simp [bicK]
      · rcases e1 with ⟨-, h⟩ | ⟨-, h, -⟩ <;> simp [dom] at h
      · simp [bicK]
    · cases h

/-- `L_i` は極大二部クリーク。 -/
lemma bicL_isMaximal (i : Fin n) : IsMaximal (Edge arc) (bicL i) := by
  refine ⟨bicL_isBiclique i, ?_⟩
  rintro ⟨A, D⟩ ⟨-, -, hB⟩ hA hD
  simp only at hA hD hB
  have hd : (i, LT.d) ∈ A := hA (by simp [bicL])
  have he : (i, RT.e) ∈ D := hD (by simp [bicL])
  refine Prod.ext (Finset.Subset.antisymm ?_ hA) (Finset.Subset.antisymm ?_ hD)
  · rintro ⟨j, x⟩ hl
    have e1 := hB _ hl _ he
    simp only [Edge] at e1
    rcases e1 with ⟨rfl, h⟩ | ⟨-, h, -⟩
    · cases x
      · simp [dom] at h
      · simp [bicL]
      · simp [bicL]
    · cases h
  · rintro ⟨j, y⟩ hr
    have e1 := hB _ hd _ hr
    simp only [Edge] at e1
    rcases e1 with ⟨rfl, h⟩ | ⟨h, -, -⟩
    · cases y
      · simp [dom] at h
      · simp [bicL]
      · simp [bicL]
    · cases h

/-- **両側 2 頂点以上の極大二部クリークは `K_i` か `L_i` そのもの**（`big_biclique_in_domino` と極大性）。 -/
lemma big_maximal_eq (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc) {K : Bic n}
    (hK : IsMaximal (Edge arc) K) (h1 : 2 ≤ K.1.card) (h2 : 2 ≤ K.2.card) :
    ∃ i, K = bicK i ∨ K = bicL i := by
  obtain ⟨i, hi⟩ := big_biclique_in_domino ho h3 h4 hK.1.2.2 h1 h2
  refine ⟨i, ?_⟩
  rcases hi with ⟨hA, hD⟩ | ⟨hA, hD⟩
  · exact Or.inl (hK.2 _ (bicK_isBiclique i) hA hD).symm
  · exact Or.inr (hK.2 _ (bicL_isBiclique i) hA hD).symm

lemma bicK_ne_starX (i : Fin n) (x : Fin n × LT) : bicK i ≠ starX (Edge arc) x := by
  intro h
  have h1 := congrArg Prod.fst h
  have ha : (i, LT.a) ∈ (starX (Edge arc) x).1 := h1 ▸ (by simp [bicK])
  have hz : (i, LT.z) ∈ (starX (Edge arc) x).1 := h1 ▸ (by simp [bicK])
  rw [mem_starX_fst] at ha hz
  rw [← hz] at ha
  simp at ha

lemma bicL_ne_starX (i : Fin n) (x : Fin n × LT) : bicL i ≠ starX (Edge arc) x := by
  intro h
  have h1 := congrArg Prod.fst h
  have hd : (i, LT.d) ∈ (starX (Edge arc) x).1 := h1 ▸ (by simp [bicL])
  have hz : (i, LT.z) ∈ (starX (Edge arc) x).1 := h1 ▸ (by simp [bicL])
  rw [mem_starX_fst] at hd hz
  rw [← hz] at hd
  simp at hd

lemma bicK_ne_starY (i : Fin n) (y : Fin n × RT) : bicK i ≠ starY (Edge arc) y := by
  intro h
  have h2 := congrArg Prod.snd h
  have hb : (i, RT.b) ∈ (starY (Edge arc) y).2 := h2 ▸ (by simp [bicK])
  have hc : (i, RT.c) ∈ (starY (Edge arc) y).2 := h2 ▸ (by simp [bicK])
  rw [mem_starY_snd] at hb hc
  rw [← hc] at hb
  simp at hb

lemma bicL_ne_starY (i : Fin n) (y : Fin n × RT) : bicL i ≠ starY (Edge arc) y := by
  intro h
  have h2 := congrArg Prod.snd h
  have he : (i, RT.e) ∈ (starY (Edge arc) y).2 := h2 ▸ (by simp [bicL])
  have hc : (i, RT.c) ∈ (starY (Edge arc) y).2 := h2 ▸ (by simp [bicL])
  rw [mem_starY_snd] at he hc
  rw [← hc] at he
  simp at he

/-- `B` に孤立辺は無い（左の星と右の星は一致しない）。 -/
lemma starX_ne_starY (x : Fin n × LT) (y : Fin n × RT) :
    starX (Edge arc) x ≠ starY (Edge arc) y := by
  intro h
  have h2 := congrArg Prod.snd h
  obtain ⟨i, s⟩ := x
  have hc : (i, RT.c) ∈ (starX (Edge arc) (i, s)).2 := by
    rw [mem_starX_snd]; cases s <;> simp [Edge, dom]
  have hc' := h2 ▸ hc
  rw [mem_starY_snd] at hc'
  cases s
  · have hb : (i, RT.b) ∈ (starX (Edge arc) (i, LT.a)).2 := by rw [mem_starX_snd]; simp [Edge, dom]
    have hb' := h2 ▸ hb
    rw [mem_starY_snd, ← hc'] at hb'
    simp at hb'
  · have he : (i, RT.e) ∈ (starX (Edge arc) (i, LT.d)).2 := by rw [mem_starX_snd]; simp [Edge, dom]
    have he' := h2 ▸ he
    rw [mem_starY_snd, ← hc'] at he'
    simp at he'
  · have hb : (i, RT.b) ∈ (starX (Edge arc) (i, LT.z)).2 := by rw [mem_starX_snd]; simp [Edge, dom]
    have hb' := h2 ▸ hb
    rw [mem_starY_snd, ← hc'] at hb'
    simp at hb'

/-- **辺 `xy` の路の内点は、`xy` を含む `K_{x.1}` か `L_{x.1}` だけ。** -/
lemma mid_iff (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {x : Fin n × LT} {y : Fin n × RT} (hxy : Edge arc x y) (m : Node (Fin n × LT) (Fin n × RT)) :
    Mid (E := Edge arc) x y m ↔
      (m = .el (bicK x.1) ∧ x ∈ (bicK x.1).1 ∧ y ∈ (bicK x.1).2) ∨
        (m = .el (bicL x.1) ∧ x ∈ (bicL x.1).1 ∧ y ∈ (bicL x.1).2) := by
  constructor
  · intro hm
    obtain ⟨K, rfl, hK, hx, hy, h1, h2⟩ := mid_el hxy hm
    obtain ⟨i, rfl | rfl⟩ := big_maximal_eq ho h3 h4 hK h1 h2
    · have : x.1 = i := by
        simp only [bicK, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rfl
      subst this
      exact Or.inl ⟨rfl, hx, hy⟩
    · have : x.1 = i := by
        simp only [bicL, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rfl
      subst this
      exact Or.inr ⟨rfl, hx, hy⟩
  · rintro (⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩)
    · exact mid_of_maximal (bicK_isMaximal _) hx hy (bicK_ne_starX _ _) (bicK_ne_starY _ _)
    · exact mid_of_maximal (bicL_isMaximal _) hx hy (bicL_ne_starX _ _) (bicL_ne_starY _ _)

/-- `K_i` と `L_i` は比較不能（同じ要素なら狭義順序でない）。 -/
lemma mid_antichain (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {x : Fin n × LT} {y : Fin n × RT} (hxy : Edge arc x y) :
    ∀ m₁ m₂, Mid (E := Edge arc) x y m₁ → Mid (E := Edge arc) x y m₂ → ¬ Down m₁ m₂ := by
  intro m₁ m₂ h1 h2 hd
  rw [mid_iff ho h3 h4 hxy] at h1 h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact down_irrefl _ hd
  · -- Lt (el L) (el K): L.2 ⊆ K.2 は偽（e ∉ {b, c}）
    have := hd.2.1 (show (x.1, RT.e) ∈ (bicL x.1).2 by simp [bicL])
    simp [bicK] at this
  · have := hd.2.1 (show (x.1, RT.b) ∈ (bicK x.1).2 by simp [bicK])
    simp [bicL] at this
  · exact down_irrefl _ hd

/-- 中心辺の条件: `x = z_i` かつ `y = c_i`。 -/
lemma both_iff {x : Fin n × LT} {y : Fin n × RT} :
    ((x ∈ (bicK x.1).1 ∧ y ∈ (bicK x.1).2) ∧ (x ∈ (bicL x.1).1 ∧ y ∈ (bicL x.1).2)) ↔
      (x.2 = .z ∧ y = (x.1, .c)) := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  cases s <;> cases t <;> simp [bicK, bicL, eq_comm]

/-- **路の数の表。** 非辺で 0、中心辺 `z_i c_i` で 2、他の辺で 1。 -/
theorem pathCount_domino (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    (x : Fin n × LT) (y : Fin n × RT) :
    pathCount (Edge arc) x y =
      if Edge arc x y then (if x.2 = .z ∧ y = (x.1, .c) then 2 else 1) else 0 := by
  split_ifs with hxy hzc
  · -- 中心辺: 内点は K_i と L_i の 2 個
    have hb := both_iff.2 hzc
    have hset : {m | Mid (E := Edge arc) x y m} = {.el (bicK x.1), .el (bicL x.1)} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        mid_iff ho h3 h4 hxy]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨h, hb.1⟩
        · exact Or.inr ⟨h, hb.2⟩
    rw [pathCount_of_antichain hxy (starX_ne_starY x y) (mid_antichain ho h3 h4 hxy)
      ⟨.el (bicK x.1), (mid_iff ho h3 h4 hxy _).2 (Or.inl ⟨rfl, hb.1⟩)⟩, hset]
    apply Set.ncard_pair
    intro h
    have := congrArg (fun u : Node (Fin n × LT) (Fin n × RT) =>
      match u with | .el K => (x.1, LT.a) ∈ K.1 | _ => False) h
    simp [bicK, bicL] at this
  · by_cases hm : ∃ m, Mid (E := Edge arc) x y m
    · rw [pathCount_of_antichain hxy (starX_ne_starY x y) (mid_antichain ho h3 h4 hxy) hm]
      obtain ⟨m₀, hm₀⟩ := hm
      rw [Set.ncard_eq_one]
      refine ⟨m₀, Set.eq_singleton_iff_unique_mem.2 ⟨hm₀, fun m hm' => ?_⟩⟩
      have h1 := (mid_iff ho h3 h4 hxy _).1 hm'
      have h2 := (mid_iff ho h3 h4 hxy _).1 hm₀
      rcases h1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;> rcases h2 with ⟨rfl, c2⟩ | ⟨rfl, c2⟩
      · rfl
      · exact (hzc (both_iff.1 ⟨c1, c2⟩)).elim
      · exact (hzc (both_iff.1 ⟨c2, c1⟩)).elim
      · rfl
    · exact pathCount_of_no_mid hxy (starX_ne_starY x y) hm
  · rw [pathCount, paths_eq_empty hxy, Set.ncard_empty]

lemma paths_finite (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    (x : Fin n × LT) (y : Fin n × RT) : (paths (Edge arc) x y).Finite := by
  by_cases hxy : Edge arc x y
  · exact paths_finite_of_antichain hxy (starX_ne_starY x y) (mid_antichain ho h3 h4 hxy)
  · rw [paths_eq_empty hxy]; exact Set.finite_empty

/-- 中心辺の条件を右頂点の側から書く。 -/
lemma center_iff {x : Fin n × LT} {y : Fin n × RT} :
    (x.2 = .z ∧ y = (x.1, .c)) ↔ (y.2 = .c ∧ x = (y.1, .z)) := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma center_edge (i : Fin n) : Edge arc (i, .z) (i, .c) := Or.inl ⟨rfl, rfl⟩

/-- 各項を「辺の指示関数 + 中心辺の指示関数」に分ける。 -/
lemma pathCount_split (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    (x : Fin n × LT) (y : Fin n × RT) :
    pathCount (Edge arc) x y =
      (if Edge arc x y then 1 else 0) + (if x.2 = .z ∧ y = (x.1, .c) then 1 else 0) := by
  rw [pathCount_domino ho h3 h4]
  by_cases hzc : x.2 = .z ∧ y = (x.1, .c)
  · have hxy : Edge arc x y := by
      obtain ⟨i, s⟩ := x
      obtain ⟨h1, rfl⟩ := hzc
      simp only at h1
      subst h1
      exact center_edge i
    simp only [if_pos hxy, if_pos hzc]
  · simp only [if_neg hzc]
    by_cases hxy : Edge arc x y <;> simp [hxy]

/-- `|P(i, ∗)| = d_B(x_i) + [x_i は z 型]`。 -/
theorem ncard_pathsFrom_domino (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    (x : Fin n × LT) :
    (pathsFrom (Edge arc) x).ncard = degX (Edge arc) x + if x.2 = .z then 1 else 0 := by
  rw [ncard_pathsFrom x (paths_finite ho h3 h4 x)]
  simp_rw [pathCount_split ho h3 h4 x]
  rw [Finset.sum_add_distrib, Finset.sum_boole, degX]
  congr 1
  by_cases hz : x.2 = .z
  · simp only [hz, true_and, if_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hz]

/-- `|P(∗, j)| = d_B(y_j) + [y_j は c 型]`。 -/
theorem ncard_pathsTo_domino (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    (y : Fin n × RT) :
    (pathsTo (Edge arc) y).ncard = degY (Edge arc) y + if y.2 = .c then 1 else 0 := by
  rw [ncard_pathsTo y (fun x => paths_finite ho h3 h4 x y)]
  simp_rw [pathCount_split ho h3 h4 _ y, center_iff]
  rw [Finset.sum_add_distrib, Finset.sum_boole, degY]
  congr 1
  by_cases hc : y.2 = .c
  · simp only [hc, true_and, if_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hc]

/-- 式 (1): `R_x(B) = 1`。 -/
theorem Rx_eq_one (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc) (hn : 0 < n) :
    Rx (Edge arc) = 1 := by
  have key : ∀ x : Fin n × LT, (pathsFrom (Edge arc) x).ncard - degX (Edge arc) x =
      if x.2 = .z then 1 else 0 := fun x => by
    rw [ncard_pathsFrom_domino ho h3 h4]; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [key]; split_ifs <;> omega
  · refine le_trans ?_ (Finset.le_sup (f := fun x => (pathsFrom (Edge arc) x).ncard - degX (Edge arc) x)
      (Finset.mem_univ ((⟨0, hn⟩ : Fin n), LT.z)))
    rw [key]
    simp

/-- 式 (2): `R_y(B) = 1`。 -/
theorem Ry_eq_one (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc) (hn : 0 < n) :
    Ry (Edge arc) = 1 := by
  have key : ∀ y : Fin n × RT, (pathsTo (Edge arc) y).ncard - degY (Edge arc) y =
      if y.2 = .c then 1 else 0 := fun y => by
    rw [ncard_pathsTo_domino ho h3 h4]; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    rw [key]; split_ifs <;> omega
  · refine le_trans ?_ (Finset.le_sup (f := fun y => (pathsTo (Edge arc) y).ncard - degY (Edge arc) y)
      (Finset.mem_univ ((⟨0, hn⟩ : Fin n), RT.c)))
    rw [key]
    simp

/-- **主定理: 帰着のグラフ `B` の冗長パラメータは `R(B) = 1`**
（`G` は向き付けられ、長さ 3・4 の閉路を持たず、頂点を 1 個以上持つ）。 -/
theorem R_eq_one (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc) (hn : 0 < n) :
    Gm.R (Edge arc) = 1 := by
  rw [Gm.R, Rx_eq_one ho h3 h4 hn, Ry_eq_one ho h3 h4 hn, max_self]

/-- 具体例: 道 0 → 1 → 2 から作る 9×9 の `B` は `R(B) = 1`（主定理の当てはめ。独立の検算ではない）。 -/
theorem pathArc_R [DecidableRel (Edge pathArc)] : Gm.R (Edge pathArc) = 1 :=
  R_eq_one pathArc_oriented pathArc_noTriangle pathArc_noSquare (by norm_num)

end BicliqueCover
