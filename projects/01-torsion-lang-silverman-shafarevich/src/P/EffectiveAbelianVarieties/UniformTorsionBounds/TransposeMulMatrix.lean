import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.KillingFormToSubmoduleCondition
open Matrix
open SiegelModularVarieties (submoduleInProof_3)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem singleIdentity_12 (R : Type) [Ring R] : adjoinEqA R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem torsionPointsEq_6 (R : Type) [Ring R] (a : Matrix ι ι ℤ) : adjoinEqA R aᵀ = (adjoinEqA R a)ᵀ := by
  ext; simp

theorem equivEqZero (R : Type) [Ring R] (γ : GL ι ℤ) : adjoinEqA R γ.1 * adjoinEqA R γ⁻¹.1 = 1 := by
  rw [← mulIdentity_14, Units.mul_inv, singleIdentity_12]

theorem mulEqOne_108 (R : Type) [Ring R] (γ : GL ι ℤ) : adjoinEqA R γ⁻¹.1 * adjoinEqA R γ.1 = 1 := by
  rw [← mulIdentity_14, Units.inv_mul, singleIdentity_12]

theorem mulEqX_6 (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : adjoinEqA R γ.1 * (adjoinEqA R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, equivEqZero, Matrix.one_mul]

theorem mulEqX_7 (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (adjoinEqA R γ⁻¹.1)ᵀ * ((adjoinEqA R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, equivEqZero, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (adjoinEqA ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (adjoinEqA ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, mulEqOne_108, one_mulVec] using this

def matrixInProof_656 (L : EvenAevalIdentityValuationData Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι subringZMod where
  toFun s := adjoinEqA subringZMod γ⁻¹.1 * L.ρ s * adjoinEqA subringZMod γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact mulEqOne_108 subringZMod γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, mulEqX_6]

end TorsionPoints.P.KillingFormToSubmoduleCondition

open Matrix TorsionPoints.P.KillingFormToSubmoduleCondition in
theorem TorsionPoints.P.polynomialIdentity (torsionPoints_2 : TorsionPoints.MatrixPosDefCondition_10) : TorsionPoints.SubmoduleIsHomogeneousCondition := by
  intro Γ ι _ _ _ L χ fMembership
  obtain ⟨E, hj, ⟨hEt, hpd⟩, hinv⟩ := fMembership
  obtain ⟨γ, w, hw⟩ := torsionPoints_2 ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1)ᵀ * TorsionPoints.adjoinEqA ℝ (γ.1ᵀ * E * γ.1) =
      (TorsionPoints.adjoinEqA ℝ γ.1)ᵀ * (L.jᵀ * TorsionPoints.adjoinEqA ℝ E) * TorsionPoints.adjoinEqA ℝ γ.1 := by
    rw [TorsionPoints.mulIdentity_14, TorsionPoints.mulIdentity_14, torsionPointsEq_6]
    simp only [transpose_mul, Matrix.mul_assoc, mulEqX_7]
  refine ⟨γ, ⟨TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1, matrixInProof_656 L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show TorsionPoints.adjoinEqA ℝ γ.1 * (TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1) = L.j * TorsionPoints.adjoinEqA ℝ γ.1
    simp only [Matrix.mul_assoc, mulEqX_6]
  · show TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1 * (TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1 * L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1) = L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1
    simp only [Matrix.mul_assoc, mulEqX_6]
  · show TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j = TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1 * TorsionPoints.adjoinEqA ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, equivEqZero, Matrix.mul_one]
  · show TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1 * L.ρ s = TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1 * L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1 * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1
    simp only [Matrix.mul_assoc, equivEqZero, Matrix.mul_one]
  · show TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1 * (TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, mulEqX_6]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, mulEqOne_108]
  · simp only [transpose_mul, transpose_transpose, hEt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1)ᵀ * TorsionPoints.adjoinEqA ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1 * L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1)ᵀ * TorsionPoints.adjoinEqA TorsionPoints.subringZMod (γ.1ᵀ * E * γ.1) *
        (TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ⁻¹.1 * L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1) = χ s • TorsionPoints.adjoinEqA TorsionPoints.subringZMod (γ.1ᵀ * E * γ.1)
    rw [TorsionPoints.mulIdentity_14, TorsionPoints.mulIdentity_14, torsionPointsEq_6]
    simp only [transpose_mul, Matrix.mul_assoc, mulEqX_7, mulEqX_6]
    rw [show (L.ρ s)ᵀ * (TorsionPoints.adjoinEqA TorsionPoints.subringZMod E * (L.ρ s * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1)) =
      ((L.ρ s)ᵀ * TorsionPoints.adjoinEqA TorsionPoints.subringZMod E * L.ρ s) * TorsionPoints.adjoinEqA TorsionPoints.subringZMod γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show SiegelModularVarieties.submoduleInProof_3 _ ((TorsionPoints.adjoinEqA ℝ γ⁻¹.1 * L.j * TorsionPoints.adjoinEqA ℝ γ.1)ᵀ * TorsionPoints.adjoinEqA ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
