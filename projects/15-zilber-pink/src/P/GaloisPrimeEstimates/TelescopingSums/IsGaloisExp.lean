module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def quantitativeInProof_8 (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure MvPolynomialReflMoveIntegerCases (g : TendstoFinsetSumCondition) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → DepTauCardDepData g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  commRingCatIdentity : ∀ r τ' i, (S r τ').φ i = 1
  valuationLeOne_2 : ∀ r τ' i, (S r τ').f i ≤ n
  yEqZero : ∀ τ' i, (S 0 τ').f i = 0
  logPos : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  lab_3 : ∀ r < R, ∀ i, (S (r + 1) (quantitativeInProof_8 R τ₀ τ₁ r)).f i =
    (S r (quantitativeInProof_8 R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  hAddIdentity_2 : ∀ r < R, ∀ τ', τ' ≠ quantitativeInProof_8 R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def MvPolynomialReflMoveIntegerCases.mono {g : TendstoFinsetSumCondition} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ sumSubtypeAddSumSubtype : ℝ} (C : MvPolynomialReflMoveIntegerCases g n R τ₀ τ₁ ϑ) (h : ϑ ≤ sumSubtypeAddSumSubtype) :
    MvPolynomialReflMoveIntegerCases g n R τ₀ τ₁ sumSubtypeAddSumSubtype :=
  { C with logPos := fun r hr => (C.logPos r hr).trans h }

end ZeroFreeHalfPlane.Field.QuantitativeImpl
