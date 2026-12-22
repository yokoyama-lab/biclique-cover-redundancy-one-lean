import BicliqueCover.Defs

/-! 上界: 頂点被覆 `S` から大きさ `2n + |S|` 以下の辺被覆を作る。 -/

namespace BicliqueCover

open LT RT

variable {n : ℕ} (arc : Fin n → Fin n → Prop)

open Classical in
/-- 星 `X_{a_i}`: 左 `{a_i}`、右 `N(a_i)`。 -/
noncomputable def starA (i : Fin n) : Bic n :=
  ({(i, .a)}, Finset.univ.filter (fun r => Edge arc (i, .a) r))

open Classical in
/-- 星 `Y_{b_i}`: 左 `N(b_i)`、右 `{b_i}`。 -/
noncomputable def starB (i : Fin n) : Bic n :=
  (Finset.univ.filter (fun l => Edge arc l (i, .b)), {(i, .b)})

/-- `K_i = ({a_i, z_i}, {b_i, c_i})`。 -/
def bicK (i : Fin n) : Bic n := ({(i, .a), (i, .z)}, {(i, .b), (i, .c)})

/-- `L_i = ({d_i, z_i}, {e_i, c_i})`。 -/
def bicL (i : Fin n) : Bic n := ({(i, .d), (i, .z)}, {(i, .e), (i, .c)})

/-- 原稿の上界の族。 -/
noncomputable def upperFamily (S : Finset (Fin n)) : Finset (Bic n) :=
  Finset.univ.image bicL ∪ (Finset.univ \ S).image bicK ∪ S.image (starA arc) ∪
    S.image (starB arc)

theorem upperFamily_card_le (S : Finset (Fin n)) :
    (upperFamily arc S).card ≤ 2 * n + S.card := by
  classical
  unfold upperFamily
  have h1 := Finset.card_union_le
    (Finset.univ.image bicL ∪ (Finset.univ \ S).image bicK ∪ S.image (starA arc))
    (S.image (starB arc))
  have h2 := Finset.card_union_le
    (Finset.univ.image bicL ∪ (Finset.univ \ S).image bicK) (S.image (starA arc))
  have h3 := Finset.card_union_le
    (Finset.univ.image (bicL (n := n))) ((Finset.univ \ S).image bicK)
  have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := bicL)
  have h5 := Finset.card_image_le (s := (Finset.univ \ S : Finset (Fin n))) (f := bicK)
  have h6 := Finset.card_image_le (s := S) (f := starA arc)
  have h7 := Finset.card_image_le (s := S) (f := starB arc)
  have h8 : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have h9 : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  simp only [Finset.card_univ, Fintype.card_fin] at h4
  omega

theorem upperFamily_isCover (S : Finset (Fin n)) (hS : IsVC arc S) :
    IsCover arc (upperFamily arc S) := by
  classical
  have memL : ∀ i, bicL i ∈ upperFamily arc S := fun i => by
    unfold upperFamily; simp
  have memK : ∀ i, i ∉ S → bicK i ∈ upperFamily arc S := fun i hi => by
    unfold upperFamily; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨i, by simpa using hi, rfl⟩))
  have memA : ∀ i, i ∈ S → starA arc i ∈ upperFamily arc S := fun i hi => by
    unfold upperFamily; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have memB : ∀ i, i ∈ S → starB arc i ∈ upperFamily arc S := fun i hi => by
    unfold upperFamily; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨i, hi, rfl⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    unfold upperFamily at hX
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_sdiff] at hX
    rcases hX with ((⟨i, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
    · refine ⟨⟨(i, .d), by simp [bicL]⟩, ⟨(i, .e), by simp [bicL]⟩, ?_⟩
      intro l hl r hr
      simp only [bicL, Finset.mem_insert, Finset.mem_singleton] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp [Edge, dom]
    · refine ⟨⟨(i, .a), by simp [bicK]⟩, ⟨(i, .b), by simp [bicK]⟩, ?_⟩
      intro l hl r hr
      simp only [bicK, Finset.mem_insert, Finset.mem_singleton] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp [Edge, dom]
    · refine ⟨⟨(i, .a), by simp [starA]⟩, ⟨(i, .b), by simp [starA, Edge, dom]⟩, ?_⟩
      intro l hl r hr
      simp only [starA, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl hr
      subst hl; exact hr
    · refine ⟨⟨(i, .a), by simp [starB, Edge, dom]⟩, ⟨(i, .b), by simp [starB]⟩, ?_⟩
      intro l hl r hr
      simp only [starB, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl hr
      subst hr; exact hl
  · rintro ⟨i, x⟩ ⟨j, y⟩ hE
    rcases hE with ⟨hij, hd⟩ | ⟨hx, hy, harc⟩
    · simp only at hij hd
      subst hij
      by_cases hi : i ∈ S
      · cases x <;> cases y <;> simp [dom] at hd
        · exact ⟨starA arc i, memA i hi, by simp [starA, Edge, dom]⟩
        · exact ⟨starA arc i, memA i hi, by simp [starA, Edge, dom]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨starB arc i, memB i hi, by simp [starB, Edge, dom]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
      · cases x <;> cases y <;> simp [dom] at hd
        · exact ⟨bicK i, memK i hi, by simp [bicK]⟩
        · exact ⟨bicK i, memK i hi, by simp [bicK]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨bicK i, memK i hi, by simp [bicK]⟩
        · exact ⟨bicL i, memL i, by simp [bicL]⟩
        · exact ⟨bicK i, memK i hi, by simp [bicK]⟩
    · simp only at hx hy harc
      subst hx; subst hy
      rcases hS i j harc with hi | hj
      · exact ⟨starA arc i, memA i hi, by simp [starA, Edge, harc]⟩
      · exact ⟨starB arc j, memB j hj, by simp [starB, Edge, harc]⟩

end BicliqueCover
