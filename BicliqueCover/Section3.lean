import BicliqueCover.Cuts

/-!
# 研究速報 第 3 節: 定理 1 の前半と、その後の考察

4×4 の反例 `B` は `RedundancyTest.Ekyo`（行 0111/1011/1001/0010、0 始まりで `x_1 ↦ 0` など）。

* `theorem1_counterexample`: `R(B) = 1`、最小カット 4、最小被覆 3。
* (C1) `coverKyo_maximal`: 最小被覆 `{X_1, K, Y_3}` の各要素は極大二部クリーク（`IsMaximal`）。
  `kyo_not_cut_maximal`: したがって、被覆の要素を極大二部クリークに限っても Thm. 4 の反例。
* (C2) `domino_not_cut`: ドミノ `B − {x_4, y_2}`（`Edom`）で、被覆 `{X_1, X_3, K, Y_3}` は全辺を被覆するが、
  路 `X_2 → L → Y_4` と交わらない（カットでない）。`edom_iso` は `Edom` がドミノと同型であること、
  `kyo_deg_x4`, `kyo_deg_y2` は `x_4, y_2` の次数が 1 であること。
* (C3) `caseTwo_fails`: 被覆 `{X_1, K, Y_3}` のどの要素も「`L` の辺を 2 本以上含み、かつ `x_2 y_4` を含む」を
  満たさない。

最小被覆（`minCover`）は `K_s(B)` の要素からなる被覆の最小の大きさとして定義する。
どの二部クリークも `K_s(B)` の要素に広げられるので、任意の二部クリークによる最小被覆と同じ値になる
（この一般の対応は、このファイルでは証明していない）。
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace BicliqueCover

namespace Letter

open Gm RedundancyTest Theorem4Test

/-! ## 路の所属を `K_s(B)` の列挙から示す一般の補題 -/

section PathMem

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {E : α → β → Prop} [DecidableRel E] {ks : Finset (Pair α β)}

/-- 挟まる要素が無い辺では `[X_x, Y_y]` が路。 -/
theorem path2_mem (hks : ∀ K, InKs E K ↔ K ∈ ks) (hok : AntichainOK E ks) {x : α} {y : β}
    (hxy : E x y) (hne : starX E x ≠ starY E y) (h0 : midsOf E ks x y = ∅) :
    [.el (starX E x), .el (starY E y)] ∈ paths E x y := by
  rw [paths_eq_of_antichain hxy hne (antichain_of_ok hks hok hxy)]
  refine Or.inl ⟨rfl, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨K, hK, -⟩ := (mid_iff_mem hks x y m).1 hm
  rw [h0] at hK
  exact Finset.notMem_empty _ hK

/-- 挟まる要素 `K` について `[X_x, K, Y_y]` が路。 -/
theorem path3_mem (hks : ∀ K, InKs E K ↔ K ∈ ks) (hok : AntichainOK E ks) {x : α} {y : β}
    (hxy : E x y) (hne : starX E x ≠ starY E y) {K : Pair α β} (hK : K ∈ midsOf E ks x y) :
    [.el (starX E x), .el K, .el (starY E y)] ∈ paths E x y := by
  rw [paths_eq_of_antichain hxy hne (antichain_of_ok hks hok hxy)]
  exact Or.inr ⟨.el K, (mid_iff_mem hks x y _).2 ⟨K, hK, rfl⟩, rfl⟩

end PathMem

/-! ## (C1) 最小被覆 `{X_1, K, Y_3}` の各要素は極大 -/

/-- **(C1)** 被覆 `{X_1, K, Y_3}` の各要素は極大二部クリーク（`K_M(B)` の要素）。 -/
theorem coverKyo_maximal : ∀ K ∈ coverKyo, IsMaximal Ekyo K := by decide +kernel

/-- **(C1) のまとめ。** 要素がすべて極大二部クリークの被覆で、カットでないもの（`R = 1`）。 -/
theorem kyo_not_cut_maximal :
    R Ekyo = 1 ∧ (∀ K ∈ coverKyo, IsMaximal Ekyo K) ∧ Covers Ekyo coverKyo ∧
      ¬ IsCut Ekyo coverKyo :=
  ⟨kyo_not_cut.1, coverKyo_maximal, kyo_not_cut.2.1, kyo_not_cut.2.2⟩

/-! ## (C2) ドミノ `B − {x_4, y_2}` -/

/-- 左頂点 `x_1, x_2, x_3`（`Ekyo` の添字 0, 1, 2）。 -/
def domL : Fin 3 → Fin 4 := ![0, 1, 2]

/-- 右頂点 `y_1, y_3, y_4`（`Ekyo` の添字 0, 2, 3）。 -/
def domR : Fin 3 → Fin 4 := ![0, 2, 3]

/-- ドミノ `B − {x_4, y_2}`: `B` から `x_4`（添字 3）と `y_2`（添字 1）を除いた誘導部分グラフ。 -/
def Edom (i j : Fin 3) : Prop := Ekyo (domL i) (domR j)

instance : DecidableRel Edom := fun i j => by unfold Edom; infer_instance

/-- `x_4` の次数は 1（隣接するのは `y_3` だけ）。 -/
theorem kyo_deg_x4 : ∀ j, Ekyo 3 j ↔ j = 2 := by decide

/-- `y_2` の次数は 1（隣接するのは `x_1` だけ）。 -/
theorem kyo_deg_y2 : ∀ i, Ekyo i 1 ↔ i = 0 := by decide

/-- `Edom` はドミノ（帰着の `B` で `n = 1`、`Edge noArc`）と同型:
`x_1, x_2, x_3 ↦ a, z, d`, `y_1, y_3, y_4 ↦ e, b, c`。 -/
theorem edom_iso :
    Function.Bijective (![(0, .a), (0, .z), (0, .d)] : Fin 3 → Fin 1 × LT) ∧
      Function.Bijective (![(0, .e), (0, .b), (0, .c)] : Fin 3 → Fin 1 × RT) ∧
      ∀ i j, Edom i j ↔
        Edge noArc ((![(0, .a), (0, .z), (0, .d)] : Fin 3 → Fin 1 × LT) i)
          ((![(0, .e), (0, .b), (0, .c)] : Fin 3 → Fin 1 × RT) j) := by
  decide +kernel

/-- ドミノの `K_s(B)`: 左の星 3 個、右の星 3 個（うち `X_2`, `Y_4` は極大）、`K`, `L`。 -/
def ksDom : Finset (Pair (Fin 3) (Fin 3)) :=
  {({0}, {1, 2}), ({1}, {0, 1, 2}), ({2}, {0, 2}), ({1, 2}, {0}), ({0, 1}, {1}),
    ({0, 1, 2}, {2}), ({1, 2}, {0, 2}), ({0, 1}, {1, 2})}

theorem dom_ks : ∀ K, InKs Edom K ↔ K ∈ ksDom := by decide +kernel

theorem dom_ok : AntichainOK Edom ksDom := by decide +kernel

theorem dom_R : R Edom = 1 := by
  rw [R_eq_Rcomp dom_ks dom_ok]
  decide +kernel

/-- ドミノの `L = ({x_1, x_2}, {y_3, y_4})`（`Edom` の添字で `({0, 1}, {1, 2})`）。 -/
def Ldom : Pair (Fin 3) (Fin 3) := ({0, 1}, {1, 2})

/-- ドミノの `K = ({x_2, x_3}, {y_1, y_4})`。 -/
def Kdom : Pair (Fin 3) (Fin 3) := ({1, 2}, {0, 2})

/-- 被覆 `{X_1, X_3, K, Y_3}`（ドミノの中の星）。 -/
def coverDom : Finset (Pair (Fin 3) (Fin 3)) :=
  {starX Edom 0, starX Edom 2, Kdom, starY Edom 1}

/-- 路 `X_2 → L → Y_4`（`x_2 ↦ 1`, `y_4 ↦ 2`）。 -/
def pathDom : List (Node (Fin 3) (Fin 3)) :=
  [.el (starX Edom 1), .el Ldom, .el (starY Edom 2)]

theorem pathDom_mem : pathDom ∈ paths Edom 1 2 :=
  path3_mem dom_ks dom_ok (by decide) (by decide +kernel) (by decide +kernel)

/-- **(C2)** ドミノ `B − {x_4, y_2}` は `R = 1` で、`K_s` の要素からなる被覆 `{X_1, X_3, K, Y_3}` は
全辺を被覆するが、路 `X_2 → L → Y_4` のどの要素とも一致しない。したがってカットでない。 -/
theorem domino_not_cut :
    R Edom = 1 ∧ (∀ K ∈ coverDom, InKs Edom K) ∧ Covers Edom coverDom ∧
      pathDom ∈ paths Edom 1 2 ∧ (∀ K ∈ coverDom, Node.el K ∉ pathDom) ∧
      ¬ IsCut Edom coverDom := by
  have hks : ∀ K ∈ coverDom, InKs Edom K := fun K hK =>
    (dom_ks K).2 (by revert K; decide +kernel)
  have havoid : ∀ K ∈ coverDom, Node.el K ∉ pathDom := by
    have h : ∀ K ∈ coverDom, ¬ (K = starX Edom 1 ∨ K = Ldom ∨ K = starY Edom 2) := by
      decide +kernel
    intro K hK hl
    simp only [pathDom, List.mem_cons, Node.el.injEq, List.not_mem_nil, or_false] at hl
    exact h K hK hl
  refine ⟨dom_R, hks, by decide +kernel, pathDom_mem, havoid, fun h => ?_⟩
  obtain ⟨K, hK, hl⟩ := h.2 1 2 pathDom pathDom_mem
  exact havoid K hK hl

/-- 補足: 3 個の被覆 `{X_1, K, Y_3}` もドミノの被覆で、同じ路と交わらない（`X_3` は無くてもよい）。 -/
theorem domino_not_cut_three :
    Covers Edom {starX Edom 0, Kdom, starY Edom 1} ∧
      ¬ IsCut Edom {starX Edom 0, Kdom, starY Edom 1} := by
  have havoid : ∀ K ∈ ({starX Edom 0, Kdom, starY Edom 1} : Finset (Pair (Fin 3) (Fin 3))),
      ¬ (K = starX Edom 1 ∨ K = Ldom ∨ K = starY Edom 2) := by decide +kernel
  refine ⟨by decide +kernel, fun h => ?_⟩
  obtain ⟨K, hK, hl⟩ := h.2 1 2 pathDom pathDom_mem
  simp only [pathDom, List.mem_cons, Node.el.injEq, List.not_mem_nil, or_false] at hl
  exact havoid K hK hl

/-! ## (C3) Thm. 4 の証明の Case 2 の仮定 -/

/-- `B` の `L = ({x_1, x_2}, {y_3, y_4})`。 -/
def Lkyo : Pair (Fin 4) (Fin 4) := ({0, 1}, {2, 3})

/-- 二部クリーク `K` が含む `L` の辺（`K` と `L` の両方に含まれる辺）。 -/
def sharedL (K : Pair (Fin 4) (Fin 4)) : Finset (Fin 4 × Fin 4) :=
  (K.1 ∩ Lkyo.1) ×ˢ (K.2 ∩ Lkyo.2)

/-- **(C3)** `X_1` は `L` の辺を 2 本以上含むが `x_2 y_4`（添字 `(1, 3)`）を含まない。`K` が含む `L` の辺は
`x_2 y_4` だけ。被覆 `{X_1, K, Y_3}` のどの要素も「`L` の辺を 2 本以上含み、そのうち 1 本が `x_2 y_4`」で
はない。 -/
theorem caseTwo_fails :
    Lkyo ∈ ksKyo ∧ IsMaximal Ekyo Lkyo ∧
      2 ≤ (sharedL (starX Ekyo 0)).card ∧ (1, 3) ∉ sharedL (starX Ekyo 0) ∧
      sharedL ({1, 2}, {0, 3}) = {(1, 3)} ∧
      ∀ K ∈ coverKyo, ¬ (2 ≤ (sharedL K).card ∧ (1, 3) ∈ sharedL K) := by
  decide +kernel

/-! ## (D) `B` の最小カットは 4、最小被覆は 3 -/

section MinSize

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- 最小カットの大きさ。 -/
noncomputable def minCut (E : α → β → Prop) [DecidableRel E] : ℕ :=
  sInf {n | ∃ C : Finset (Pair α β), IsCut E C ∧ C.card = n}

/-- `K_s(B)` の要素からなる被覆の最小の大きさ。 -/
noncomputable def minCover (E : α → β → Prop) [DecidableRel E] : ℕ :=
  sInf {n | ∃ F : Finset (Pair α β), (∀ K ∈ F, InKs E K) ∧ Covers E F ∧ F.card = n}

end MinSize

/-- 4 本の路の要素（組の列）: `X_1 → Y_2`, `X_2 → L → Y_4`, `X_3 → K → Y_1`, `X_4 → Y_3`。 -/
def kyoPathsP : Fin 4 → List (Pair (Fin 4) (Fin 4)) :=
  ![[starX Ekyo 0, starY Ekyo 1],
    [starX Ekyo 1, ({0, 1}, {2, 3}), starY Ekyo 3],
    [starX Ekyo 2, ({1, 2}, {0, 3}), starY Ekyo 0],
    [starX Ekyo 3, starY Ekyo 2]]

/-- 4 本の路（`Gm(B)` の頂点の列）。 -/
def kyoPaths (r : Fin 4) : List (Node (Fin 4) (Fin 4)) := (kyoPathsP r).map Node.el

theorem kyoPaths_mem : ∀ r, ∃ x y, kyoPaths r ∈ paths Ekyo x y := by
  intro r
  fin_cases r
  · exact ⟨0, 1, path2_mem kyo_ks kyo_ok (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1, 3, path3_mem kyo_ks kyo_ok (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2, 0, path3_mem kyo_ks kyo_ok (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, 2, path2_mem kyo_ks kyo_ok (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem kyoPathsP_disjoint : ∀ r s : Fin 4, ∀ K ∈ kyoPathsP r, K ∈ kyoPathsP s → r = s := by
  decide +kernel

/-- 4 本の路は互いに要素を共有しない。 -/
theorem kyoPaths_disjoint (r s : Fin 4) (K : Pair (Fin 4) (Fin 4))
    (hr : Node.el K ∈ kyoPaths r) (hs : Node.el K ∈ kyoPaths s) : r = s := by
  have hinj : Function.Injective (Node.el : Pair (Fin 4) (Fin 4) → Node (Fin 4) (Fin 4)) :=
    fun _ _ h => Node.el.inj h
  rw [kyoPaths, List.mem_map_of_injective hinj] at hr hs
  exact kyoPathsP_disjoint r s K hr hs

/-- `B` のカットはどれも 4 個以上。 -/
theorem kyo_card_cut_ge {C : Finset (Pair (Fin 4) (Fin 4))} (hC : IsCut Ekyo C) : 4 ≤ C.card := by
  have hp : ∀ r : Fin 4, ∃ K ∈ C, Node.el K ∈ kyoPaths r := fun r => by
    obtain ⟨x, y, h⟩ := kyoPaths_mem r
    exact hC.2 x y _ h
  choose f hfC hfp using hp
  have hinj : Function.Injective f := fun r s h =>
    kyoPaths_disjoint r s (f r) (hfp r) (h ▸ hfp s)
  calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ ≤ C.card := Finset.card_le_card_of_injOn f (by intro r _; exact hfC r) hinj.injOn

/-- **`B` の最小カットは 4**（Gm の定義で）。 -/
theorem kyo_min_cut : minCut Ekyo = 4 := by
  have hcut : IsCut Ekyo (coverKyo ∪ {starX Ekyo 1}) := kyo_cut_union
  have hc4 : (coverKyo ∪ {starX Ekyo 1}).card = 4 := by decide +kernel
  unfold minCut
  apply le_antisymm
  · exact Nat.sInf_le (show 4 ∈ {n | ∃ C : Finset (Pair (Fin 4) (Fin 4)), IsCut Ekyo C ∧
      C.card = n} from ⟨_, hcut, hc4⟩)
  · refine le_csInf ⟨4, ⟨_, hcut, hc4⟩⟩ ?_
    rintro n ⟨C, hC, rfl⟩
    exact kyo_card_cut_ge hC

/-- `K_s(B)` の要素 2 個以下の族は `B` の被覆でない。 -/
theorem kyo_cover_ge {F : Finset (Pair (Fin 4) (Fin 4))} (hF : ∀ K ∈ F, InKs Ekyo K)
    (hcov : Covers Ekyo F) : 3 ≤ F.card := by
  by_contra hlt
  have hsub : ∀ K ∈ F, K ∈ ksKyo := fun K hK => (kyo_ks K).1 (hF K hK)
  rcases F.eq_empty_or_nonempty with rfl | ⟨K₁, hK₁⟩
  · obtain ⟨K, hK, -⟩ := hcov 0 1 (by decide)
    exact Finset.notMem_empty _ hK
  · by_cases h2 : ∃ K₂ ∈ F, K₂ ≠ K₁
    · obtain ⟨K₂, hK₂, hne⟩ := h2
      have hF2 : F = {K₁, K₂} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro K hK
          simp only [Finset.mem_insert, Finset.mem_singleton] at hK
          rcases hK with rfl | rfl <;> assumption
        · rw [Finset.card_pair hne.symm]; omega
      exact kyo_no_cover_pair K₁ (hsub _ hK₁) K₂ (hsub _ hK₂) (hF2 ▸ hcov)
    · push Not at h2
      have hF1 : F = {K₁, K₁} := by
        ext K
        simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
        exact ⟨h2 K, fun h => h ▸ hK₁⟩
      exact kyo_no_cover_pair K₁ (hsub _ hK₁) K₁ (hsub _ hK₁) (hF1 ▸ hcov)

/-- **`B` の最小被覆（`K_s` の要素から）は 3**。 -/
theorem kyo_min_cover : minCover Ekyo = 3 := by
  have hc3 : coverKyo.card = 3 := by decide +kernel
  unfold minCover
  apply le_antisymm
  · exact Nat.sInf_le (show 3 ∈ {n | ∃ F : Finset (Pair (Fin 4) (Fin 4)),
      (∀ K ∈ F, InKs Ekyo K) ∧ Covers Ekyo F ∧ F.card = n} from
      ⟨coverKyo, coverKyo_ks, coverKyo_covers, hc3⟩)
  · refine le_csInf ⟨3, ⟨coverKyo, coverKyo_ks, coverKyo_covers, hc3⟩⟩ ?_
    rintro n ⟨F, hF, hcov, rfl⟩
    exact kyo_cover_ge hF hcov

/-- **定理 1 の前半。** `B` は `R(B) = 1` で、最小カットの要素数は 4、最小被覆の要素数は 3。 -/
theorem theorem1_counterexample : R Ekyo = 1 ∧ minCut Ekyo = 4 ∧ minCover Ekyo = 3 :=
  ⟨kyo_R, kyo_min_cut, kyo_min_cover⟩

end Letter

end BicliqueCover
