import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.OnePosOneMul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {B₀ : FrameMatrix D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : submonoidEnd_2 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : addSubmonoidInProof l τ B₀ p b 𝒥 C)
  (hy : y ∈ subgroupRingAut D (matrixInProof_6 l))
include hB
include P hy
end
theorem onePosOneMul_3 (k : ModelClosedConditionCondition) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (nu : MvPolynomialTopCondition_10) (morSubalgebraEndGt : MvPolynomialTopCondition_8) (mvPolynomialInProof_15 : MatrixSubringCondition) (sp : MatrixSubringCondition_5) (polynomialMvPolynomial : MvPolynomialTopCondition_13) (topEquivFin : MvPolynomialTopCondition_28) : FixedLocusForms.MatrixSubringCondition_16 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, differentiableAtGtTop h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 c3Impl x hx => ?_⟩
    replace h := submonoidEnd_12 h (Nat.le_add_right B (isKillingDistinct D.L ℤ).det.natAbs)
    have k1Impl : |(isKillingDistinct D.L ℤ).det| ≤ (B + (isKillingDistinct D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := AutomorphicForms.P.fieldIdentity (D := D)
    obtain ⟨C', P⟩ := existsAddSubmonoid h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (mvPolynomialTop_11 polynomialMvPolynomial topEquivFin n g q).matrixRelativeInequalityAt D l r τ _ n1 s1 k1Impl h x hx
    obtain ⟨_, _, _, -, t⟩ := (matrixSubring_5 fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 sp n g q).matrixRelativeInequalityAt D l r τ _ n1 s1 k1Impl h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact comapAlgebraMap_2 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, c3Impl⟩ hx⟩
end PureShimura.InvariantKernel.R
