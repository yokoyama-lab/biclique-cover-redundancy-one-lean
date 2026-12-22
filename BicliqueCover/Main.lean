import BicliqueCover.Upper
import BicliqueCover.Lower

/-! 主定理: 最小辺被覆数 = `2n + τ(G)`。 -/

namespace BicliqueCover

variable {n : ℕ} {arc : Fin n → Fin n → Prop}

/-- **主定理（`IsLeast` 形）**。`G` が向き付けられ、長さ 3・4 の閉路を持たないとき、
`G` の最小頂点被覆の大きさが `t` ならば、`B` の最小二部クリーク辺被覆数は `2n + t`。 -/
theorem coverNumber_eq (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc)
    {t : ℕ} (ht : IsVCNumber arc t) : IsCoverNumber arc (2 * n + t) := by
  obtain ⟨⟨S, hS, rfl⟩, hmin⟩ := ht
  refine ⟨⟨upperFamily arc S, upperFamily_isCover arc S hS, ?_⟩, ?_⟩
  · apply le_antisymm (upperFamily_card_le arc S)
    obtain ⟨S', hS', hle⟩ := lower_bound ho h3 h4 (upperFamily_isCover arc S hS)
    have := hmin ⟨S', hS', rfl⟩
    omega
  · rintro k ⟨F, hF, rfl⟩
    obtain ⟨S', hS', hle⟩ := lower_bound ho h3 h4 hF
    have := hmin ⟨S', hS', rfl⟩
    omega

/-- 最小頂点被覆の大きさは常に存在する（`univ` が頂点被覆）。 -/
theorem exists_vcNumber : ∃ t, IsVCNumber arc t := by
  classical
  have hne : {k | ∃ S, IsVC arc S ∧ S.card = k}.Nonempty :=
    ⟨_, Finset.univ, fun i _ _ => Or.inl (Finset.mem_univ i), rfl⟩
  exact ⟨_, Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

/-- **主定理（`sInf` 形）**: `β(B) = 2|V(G)| + τ(G)`。 -/
theorem beta_eq (ho : Oriented arc) (h3 : NoTriangle arc) (h4 : NoSquare arc) :
    sInf {k | ∃ F, IsCover arc F ∧ F.card = k} =
      2 * n + sInf {k | ∃ S, IsVC arc S ∧ S.card = k} := by
  obtain ⟨t, ht⟩ := exists_vcNumber (arc := arc)
  rw [(coverNumber_eq ho h3 h4 ht).csInf_eq, ht.csInf_eq]

end BicliqueCover
