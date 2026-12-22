import BicliqueCover.Main

/-! 具体例: 道 0 - 1 - 2（向き 0→1→2）。τ = 1 なので答えは 2·3 + 1 = 7。 -/

namespace BicliqueCover

/-- 道 0→1→2 の向き付け。 -/
def pathArc (i j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

theorem pathArc_oriented : Oriented pathArc :=
  ⟨by unfold pathArc; decide, by unfold pathArc; decide⟩

theorem pathArc_noTriangle : NoTriangle pathArc := by
  unfold NoTriangle Adj pathArc; decide

theorem pathArc_noSquare : NoSquare pathArc := by
  unfold NoSquare Adj pathArc; decide

theorem pathArc_vcNumber : IsVCNumber pathArc 1 := by
  refine ⟨⟨{1}, ?_, rfl⟩, ?_⟩
  · intro i j h
    unfold pathArc at h
    rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> simp
  · rintro k ⟨S, hS, rfl⟩
    rcases hS 0 1 (Or.inl ⟨rfl, rfl⟩) with h | h <;> exact Finset.card_pos.2 ⟨_, h⟩

/-- 道 0→1→2 から作った `B` の最小二部クリーク辺被覆数は 7。 -/
example : IsCoverNumber pathArc 7 :=
  coverNumber_eq pathArc_oriented pathArc_noTriangle pathArc_noSquare pathArc_vcNumber

end BicliqueCover
