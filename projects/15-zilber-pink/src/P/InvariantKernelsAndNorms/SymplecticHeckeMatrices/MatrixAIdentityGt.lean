import P.SiegelSubdomainBounds.SubdomainZeroEstimates.ArithmeticAction
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmonoidValuePos
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HcHbase
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleMatrix2

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 toR SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof matrixInProof_17 spanBound)
open W (matrixInProof_6 aevalIff_2 subgroupRingAut idealEqLog IsStarProjectionCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AutomorphicForms.P (mulEqArithmeticAction)
open R (continuousLinearMapProj_2 castInProof_3)
open H (auImpl Yv G TopIsAlgebraicCondition matrixZModEqEval valuePos_19 oneBound_33)
open N (ComapIdentitySubmoduleCondition)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
open scoped N.endInProof
variable {D : Dt} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {𝒥 f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
  {Γ : Subgroup (memPts D.n)} {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ}

theorem powIdentityIdentity {n : ℕ} (v : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 1 v = v := (congrArg (· *ᵥ v) L.matrixEqOne).trans (one_mulVec v)
theorem aIdentity_5 (m : y ∈ D.X) : y ∈ subgroupRingAut D (matrixInProof_6 1) := ⟨m, powIdentityIdentity y⟩
theorem belowMax {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem submonoidEnd_6 {l : FlipCondition D.n ℚ} {B' : ℕ} (h : submonoidEnd_2 D l r τ B q) (a : B ≤ B') : submonoidEnd_2 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, FixedLocusForms.Bc.impDenIdentity h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.cenImpl.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.totalDegreeEqTrace y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (FixedLocusForms.Bc.valueNonneg_24 m.1 v))⟩
theorem infLeLeftPosOfNeZero {Γ' : Subgroup (memPts D.n)} {Y' : ℕ} (L : MatrixZModCondition D Γ Y) (L' : MatrixZModCondition D Γ' Y') : MatrixZModCondition D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem maxIdentity (boundedDegreePolynomial : SiegelModularVarieties.SubringBaseCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition := SiegelModularVarieties.hcHbase boundedDegreePolynomial fractionRingAlgebraMap SiegelModularVarieties.submoduleMatrix_30
theorem coreConditionEqArithmeticAction (up : CoreConditionArithmeticAction) (s : IsStarProjectionCondition D) (h : submonoidEnd_2 D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, MatrixZModCondition D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
    SiegelModularVarieties.CoreCondition N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (isKillingDistinct D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (isKillingDistinct D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (submonoidEnd_6 h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : submonoidEnd_2 D 1 r τ B q)
include h
theorem singleInProof_4 (m : y ∈ D.X) : τ y ∈ pNeEval g := R.mvPolynomialPolynomial_3 h (aIdentity_5 m)
variable (polynomialMvPolynomial : intermediateFieldInProof D 1 τ p b 𝒥)
include polynomialMvPolynomial
theorem matrixAIdentityGt {u : Pt g → ℂ} (a : SiegelModularVarieties.DifferentiableOnMatrixCondition u) : D.OpensDifferentiableAtToMulData fun y => u (τ y) := by
  choose f f1 f2 using polynomialMvPolynomial.differentiableAtGtTop.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (aIdentity_5 m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (singleInProof_4 h m)), fun y m => congrArg u (e y m)⟩

end PureShimura.InvariantKernel.U
