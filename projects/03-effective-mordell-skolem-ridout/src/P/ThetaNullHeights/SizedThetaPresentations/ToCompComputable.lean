module
public import P.ThetaIntegralModels.KrullDimension.PrimrecNatMul

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

def ExpAlgebraMapCondition_2 (P : GenRootAlgebraMapWeightedData g M) (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M)
    (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) : Prop :=
  ArithmeticAbelianHeightsCondition_9 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧ (expInProof_16 M σ₀).1 ≠ 0 ∧
    subalgebraOpens_6 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
      (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def ArithmeticAbelianHeightsCondition_431 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ SubalgebraOpensSubmoduleCondition g M ∧ TrdegCardCondition g M ∧
  SubalgebraOpensRangeCondition g M ∧ SubalgebraOpensLinearIndependent g M ∧ ExpIdealCondition g M ∧
    ∀ P : GenRootAlgebraMapWeightedData g M, ∃ σ₀ n₂, ExpAlgebraMapCondition_2 P σ₀ n₂

def dualInProof_53 (g : ℕ) : ℕ := 4 * (dualInProof_12 g + 1)

theorem computableInProof_39 : Computable dualInProof_53 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computableDual (Computable.const 1))).of_eq fun g =>
      (dualInProof_53.eq_1 g).symm

theorem hgAIdentity {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : dualInProof_12 g ≤ M) :
    ArithmeticAbelianHeightsCondition_431 g M := by
  have hL := valuePosFactorial hM h4 hle
  have hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M := fun g' hg' => aIdentity_52 (hL.mono hg')
  obtain ⟨hfin, htrImpl, hgr, -, logHeightLeNum⟩ := hF g le_rfl
  have hradImpl := aIdentityLeRfl hL hF
  refine ⟨hg, hM, h4, hfin, htrImpl, hgr, logHeightLeNum, hradImpl, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.expNeAlgebraMap SubringCarrier.arithmeticAbelianHeights_63 hradImpl
    (GenRootAlgebraMapWeightedData.heightBound_13 SubringCarrier.arithmeticAbelianHeights_85 hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem unfoldDvdLe :
    ∀ g, 2 ≤ g → 0 < dualInProof_53 g ∧ ∀ M, 0 < M → dualInProof_53 g ∣ M → ArithmeticAbelianHeightsCondition_431 g M := by
  intro g hg
  refine ⟨by unfold dualInProof_53; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : dualInProof_12 g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold dualInProof_53 at this
    omega
  exact hgAIdentity hg hM h4 hle

end Arithmetic.AbelianHeights
