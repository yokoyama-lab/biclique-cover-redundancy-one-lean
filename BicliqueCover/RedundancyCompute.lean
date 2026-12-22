import BicliqueCover.Redundancy

/-!
# `R(B)` を `K_s(B)` の列挙から計算する（具体例の検算用）

`K_s(B)` の要素を有限集合 `ks` で列挙し（`∀ K, InKs E K ↔ K ∈ ks` は `decide` で確かめる）、
各辺の両端の星の間に挟まる要素が反鎖であれば、`|P(i, j)|` は挟まる要素の個数（無ければ 1）になる
（`Gm.pathCount_of_antichain`）。これで `R(B)` が `decide` で計算できる形に落ちる（`R_eq_Rcomp`）。

帰着のグラフ専用の補題（`RedundancyOne.lean`）は使わない。具体例の値はこのファイルの一般補題と
`decide` だけで決まるので、主定理とは独立の検算になる。
-/

set_option linter.unusedSectionVars false

namespace BicliqueCover

namespace Gm

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {E : α → β → Prop} [DecidableRel E]

instance : DecidablePred (IsBiclique E) := fun K => by unfold IsBiclique; infer_instance
instance : DecidablePred (IsMaximal E) := fun K => by unfold IsMaximal; infer_instance
instance : DecidablePred (InKs E) := fun K => by unfold InKs; infer_instance

variable (E)

/-- 辺 `xy` の両端の星の間に厳密に挟まる、`ks` の要素。 -/
def midsOf (ks : Finset (Pair α β)) (x : α) (y : β) : Finset (Pair α β) :=
  ks.filter fun K => (K ≠ starX E x ∧ K.2 ⊆ (starX E x).2 ∧ (starX E x).1 ⊆ K.1) ∧
    (starY E y ≠ K ∧ (starY E y).2 ⊆ K.2 ∧ K.1 ⊆ (starY E y).1)

/-- 挟まる要素が各辺で反鎖である。 -/
def AntichainOK (ks : Finset (Pair α β)) : Prop :=
  ∀ x y, E x y → ∀ K ∈ midsOf E ks x y, ∀ K' ∈ midsOf E ks x y,
    ¬ (K ≠ K' ∧ K.2 ⊆ K'.2 ∧ K'.1 ⊆ K.1)

instance (ks : Finset (Pair α β)) : Decidable (AntichainOK E ks) := by
  unfold AntichainOK; infer_instance

/-- 計算で得る `|P(i, j)|`。 -/
def pcOf (ks : Finset (Pair α β)) (x : α) (y : β) : ℕ :=
  if E x y then (if starX E x = starY E y then 1 else max 1 (midsOf E ks x y).card) else 0

/-- 計算で得る `R(B)`。 -/
def Rcomp (ks : Finset (Pair α β)) : ℕ :=
  max (Finset.univ.sup fun x => (∑ y, pcOf E ks x y) - degX E x)
    (Finset.univ.sup fun y => (∑ x, pcOf E ks x y) - degY E y)

variable {E}

lemma mid_iff_mem {ks : Finset (Pair α β)} (hks : ∀ K, InKs E K ↔ K ∈ ks) (x : α) (y : β)
    (m : Node α β) : Mid (E := E) x y m ↔ ∃ K ∈ midsOf E ks x y, m = .el K := by
  cases m with
  | top => simp [Mid, Down, Lt]
  | bot => simp [Mid, Down, Lt]
  | el K =>
    simp only [Mid, Down, Lt, InK, midsOf, Finset.mem_filter, Node.el.injEq, hks K]
    constructor
    · intro h; exact ⟨K, h, rfl⟩
    · rintro ⟨K', h, rfl⟩; exact h

lemma antichain_of_ok {ks : Finset (Pair α β)} (hks : ∀ K, InKs E K ↔ K ∈ ks)
    (hok : AntichainOK E ks) {x : α} {y : β} (hxy : E x y) :
    ∀ m₁ m₂, Mid (E := E) x y m₁ → Mid (E := E) x y m₂ → ¬ Down m₁ m₂ := by
  intro m₁ m₂ h1 h2 hd
  obtain ⟨K, hK, rfl⟩ := (mid_iff_mem hks x y m₁).1 h1
  obtain ⟨K', hK', rfl⟩ := (mid_iff_mem hks x y m₂).1 h2
  exact hok x y hxy K' hK' K hK hd

lemma paths_finite_of_ok {ks : Finset (Pair α β)} (hks : ∀ K, InKs E K ↔ K ∈ ks)
    (hok : AntichainOK E ks) (x : α) (y : β) : (paths E x y).Finite := by
  by_cases hxy : E x y
  · by_cases hst : starX E x = starY E y
    · rw [paths_eq_of_star_eq hst]; exact Set.finite_singleton _
    · exact paths_finite_of_antichain hxy hst (antichain_of_ok hks hok hxy)
  · rw [paths_eq_empty hxy]; exact Set.finite_empty

theorem pathCount_eq_pcOf {ks : Finset (Pair α β)} (hks : ∀ K, InKs E K ↔ K ∈ ks)
    (hok : AntichainOK E ks) (x : α) (y : β) : pathCount E x y = pcOf E ks x y := by
  unfold pcOf
  split_ifs with hxy hst
  · rw [pathCount, paths_eq_of_star_eq hst, Set.ncard_singleton]
  · by_cases hm : ∃ m, Mid (E := E) x y m
    · rw [pathCount_of_antichain hxy hst (antichain_of_ok hks hok hxy) hm]
      have hset : {m | Mid (E := E) x y m} = Node.el '' (↑(midsOf E ks x y) : Set (Pair α β)) := by
        ext m
        simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, mid_iff_mem hks]
        constructor
        · rintro ⟨K, hK, rfl⟩; exact ⟨K, hK, rfl⟩
        · rintro ⟨K, hK, rfl⟩; exact ⟨K, hK, rfl⟩
      rw [hset, Set.ncard_image_of_injective _ (fun K K' h => by simpa using h),
        Set.ncard_coe_finset]
      obtain ⟨m, hm⟩ := hm
      obtain ⟨K, hK, -⟩ := (mid_iff_mem hks x y m).1 hm
      have : 1 ≤ (midsOf E ks x y).card := Finset.card_pos.2 ⟨K, hK⟩
      omega
    · rw [pathCount_of_no_mid hxy hst hm]
      have : midsOf E ks x y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro K hK
        exact hm ⟨.el K, (mid_iff_mem hks x y _).2 ⟨K, hK, rfl⟩⟩
      simp [this]
  · rw [pathCount, paths_eq_empty hxy, Set.ncard_empty]

/-- **計算への橋渡し。** `ks` が `K_s(B)` の列挙で、各辺の挟まる要素が反鎖なら `R(B) = Rcomp ks`。 -/
theorem R_eq_Rcomp {ks : Finset (Pair α β)} (hks : ∀ K, InKs E K ↔ K ∈ ks)
    (hok : AntichainOK E ks) : R E = Rcomp E ks := by
  unfold R Rx Ry Rcomp
  congr 1
  · congr 1
    funext x
    rw [ncard_pathsFrom x (paths_finite_of_ok hks hok x)]
    simp_rw [pathCount_eq_pcOf hks hok]
  · congr 1
    funext y
    rw [ncard_pathsTo y (fun x => paths_finite_of_ok hks hok x y)]
    simp_rw [pathCount_eq_pcOf hks hok]

end Gm

end BicliqueCover
