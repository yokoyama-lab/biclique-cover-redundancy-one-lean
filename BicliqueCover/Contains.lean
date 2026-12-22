import BicliqueCover.RedundancyTest

/-!
# 誘導部分グラフとして含むこと

`ContainsKyo E` は定理 1 の反例 `B`（`RedundancyTest.Ekyo`。コメントでは `B₀` とも書く）を、
`Contains P E` と `ContainsEither P E` は行列 `P` の二部グラフを、誘導部分グラフとして含むことを表す。
-/

namespace BicliqueCover

namespace Gm

open RedundancyTest

section Kyo

variable {α β : Type*} {E : α → β → Prop}

variable (E) in
/-- `B₀` を誘導部分グラフとして含む: 単射 `f : Fin 4 → X`, `g : Fin 4 → Y` で
`E (f i) (g j) ↔ Ekyo i j` がすべての `i, j` で成り立つものがある。 -/
def ContainsKyo : Prop :=
  ∃ f : Fin 4 → α, ∃ g : Fin 4 → β, Function.Injective f ∧ Function.Injective g ∧
    ∀ i j, E (f i) (g j) ↔ Ekyo i j

/-- 4×4 の反例 `B₀` 自身は `B₀` を含む。 -/
theorem kyo_containsKyo : ContainsKyo Ekyo :=
  ⟨id, id, Function.injective_id, Function.injective_id, fun _ _ => Iff.rfl⟩

end Kyo

section Contains

variable {α α' β β' : Type*}

/-- 二部グラフ `E` が、行列 `P`（左 `m` 頂点、右 `n` 頂点）の二部グラフを誘導部分グラフとして
（左を左へ、右を右へ写して）含む。`ContainsKyo` と同じ形。 -/
def Contains {m n : ℕ} (P : Fin m → Fin n → Bool) (E : α → β → Prop) : Prop :=
  ∃ f : Fin m → α, ∃ g : Fin n → β, Function.Injective f ∧ Function.Injective g ∧
    ∀ i j, E (f i) (g j) ↔ P i j = true

/-- 左右どちら向きでも含む（`P` そのものか、`P` の転置を含む）。 -/
def ContainsEither {m n : ℕ} (P : Fin m → Fin n → Bool) (E : α → β → Prop) : Prop :=
  Contains P E ∨ Contains P (fun (y : β) (x : α) => E x y)

/-- 行列 `P` の二部グラフは `P` を含む。 -/
theorem contains_self {m n : ℕ} (P : Fin m → Fin n → Bool) :
    Contains P (fun i j => P i j = true) :=
  ⟨id, id, Function.injective_id, Function.injective_id, fun _ _ => Iff.rfl⟩

/-- 誘導部分グラフが `P` を含めば、元のグラフも含む。 -/
theorem Contains.of_restrict {m n : ℕ} {P : Fin m → Fin n → Bool} {E : α → β → Prop}
    (f : α' ↪ α) (g : β' ↪ β) (h : Contains P (fun a b => E (f a) (g b))) : Contains P E := by
  obtain ⟨p, q, hp, hq, hpq⟩ := h
  exact ⟨f ∘ p, g ∘ q, f.injective.comp hp, g.injective.comp hq, hpq⟩

/-- 同じことを「どちら向きでも」について。 -/
theorem ContainsEither.of_restrict {m n : ℕ} {P : Fin m → Fin n → Bool} {E : α → β → Prop}
    (f : α' ↪ α) (g : β' ↪ β) (h : ContainsEither P (fun a b => E (f a) (g b))) :
    ContainsEither P E := by
  rcases h with h | h
  · exact Or.inl (Contains.of_restrict f g h)
  · exact Or.inr (Contains.of_restrict (E := fun (y : β) (x : α) => E x y) g f h)

end Contains

end Gm

end BicliqueCover
