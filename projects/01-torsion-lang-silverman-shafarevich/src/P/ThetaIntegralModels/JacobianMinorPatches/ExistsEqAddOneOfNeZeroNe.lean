module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open PDerivationLifts

private theorem prodEqPow_15 {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), arithmeticAbelianHeights_10 u i = u ^ g := by
  simp [Fin.prod_univ_succ, arithmeticAbelianHeights_10]

private theorem unfoldEqInProof_60 {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (arithmeticAbelianHeights_10 u i) = arithmeticAbelianHeights_10 (f u) i := by
  unfold arithmeticAbelianHeights_10
  split_ifs <;> simp

theorem existsEqAddOneOfNeZeroNe : ArithmeticAbelianHeightsCondition_254 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 onBaseInProof φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have hminImpl : ∀ E, φ.onBase (π.denCoord.minor E) = π'.denCoord.minor E := fun E => by
    rw [π.evalIdentity_15, π'.evalIdentity_15, hR]
  have hu : IsUnit (π'.denCoord.minor π.base) := hminImpl π.base ▸ π.isUnitDenCoord.map φ.onBase
  have hdetImpl := (hF B' K _ _ _ _ π'.denCoord π'.injective).2.2.2 π.base π'.base
  have hmat : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.expBound b * π'.denCoord.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.denCoord.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (arithmeticAbelianHeights_10 (π'.denCoord.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [GenData.aevalEqZero_4, GenData.expBound, map_mul, hminImpl, unfoldEqInProof_60 φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, GenData.expBound] using h
  have := congrArg (fun M => algebraMap B' T' (π'.denCoord.minor π'.base) * M.det) hmat
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, GenData.expBound, prodEqPow_15] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.denCoord.minor π.base ^ g * x)) hdetImpl
  refine (((π'.isUnitDenCoord.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end Arithmetic.AbelianHeights.MinorPatches
