module
public import P.EllipticGaloisImages.JInvariantRadicals.PrimeZModCondition

@[expose] public section

namespace Corollaries

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem addIdentity_167 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold zMod_12
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem addIdentityEq (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : zMod_12 X Y = zMod_12 Y X := by
  rw [addIdentity_167, addIdentity_167]
  ring

theorem addIdentity_124 (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 (X + X') Y = zMod_12 X Y + zMod_12 X' Y := by
  simp only [addIdentity_167, Matrix.add_apply]
  ring

theorem addIdentity_206 (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 X (Y + Y') = zMod_12 X Y + zMod_12 X Y' := by
  simp only [addIdentity_167, Matrix.add_apply]
  ring

theorem mulIdentity_328 (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 X (c • Y) = c * zMod_12 X Y := by
  simp only [addIdentity_167, Matrix.smul_apply, smul_eq_mul]
  ring

theorem valueEqZero_1001 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : zMod_12 X 0 = 0 := by
  simp [addIdentity_167]

theorem valueNeZero_268 {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, zMod_12 Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [addIdentity_167] using h !![0, 0; 0, 1]
  · simpa [addIdentity_167] using h !![0, 0; 1, 0]
  · simpa [addIdentity_167] using h !![0, 1; 0, 0]
  · simpa [addIdentity_167] using h !![1, 0; 0, 0]

theorem matrixZModEqPow_2 (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (zMod_12 Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [valueEqZero_1001, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, hValuationIdentity_5⟩ := valueNeZero_268 hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => zMod_12 Y W
        map_zero' := by rw [addIdentityEq, valueEqZero_1001]
        map_add' := fun Y Y' => addIdentity_124 Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact hValuationIdentity_5 (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end Corollaries
