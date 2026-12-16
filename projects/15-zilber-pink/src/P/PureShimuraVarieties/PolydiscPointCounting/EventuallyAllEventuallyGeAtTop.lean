import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.PureShimuraBounds.PolydiscPointCounting.ExistsFderivContDiff
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.PiNormLeIffOfNonnegAppendRightTheory
open Matrix PureShimura PureShimura.Dt Filter PureShimuraBounds.K
variable {D : Dt} {R b : ℕ}

theorem expBound_3 (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem optionEquivLeftEqAeval_2 {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : mvPowerSeries_3 D R) (l : A 81 R ≤ b)
include h l
theorem y0Impl : ‖D.y₀‖ ≤ b := by
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (SiegelSetBounds.asIdealIdentity_2 (ValInvImpTheory.factorialBound (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (mvPolynomialValuationSubring (sAImpl h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (ValInvImpTheory.addIdentity_4.trans_le l) (u := b))
theorem mvPolynomialEqT (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hB : MvPolynomialMatrixCondition ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := SubringEqvCondition.sAImpl ForAllDataInProof.intermediateFieldSubalgebraGt h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  have : mulIdentity (sAImpl h.1) c.N 0 := ⟨(expBound_3 c).trans h.2.1.1⟩
  have : CsImpl ℝ (sAImpl h.1) c.B 1 := ⟨fun y => (CsImpl.subringLinearMap (K := ℝ) (s := sAImpl h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : CsImpl ℝ (sAImpl h.1) (D.pm D.y₀) 10 := ⟨integralBound _ 10⟩
  obtain ⟨G, k⟩ := AdelicGaloisAction.Ab.finrankIdentity c L.lieInProof_3 L.lieInProof_6 AutomorphicForms.P.mvPolynomialEqSum
  rw [c.op.2.2.2.2] at k
  exact SiegelSetBounds.asIdealIdentity_2 (ValInvImpTheory.factorialBound (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (mvPolynomialValuationSubring (sAImpl h.1) 80)
    ((optionEquivLeftEqAeval_2 _ _).mono fun u v => ⟨G, k, v⟩) (ValInvImpTheory.addIdentity_4.trans_le l) (u := b)
theorem mulEqNorm_3 (Y τ H : FlipCondition D.n ℂ) [CsImpl ℝ (sAImpl h.1) Y 30] [CsImpl ℝ (sAImpl h.1) τ 30] [CsImpl ℝ (sAImpl h.1) H 30] {e Ψ : FlipCondition D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((isKillingDistinct D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : FlipCondition D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((isKillingDistinct D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := SubringEqvCondition.sAImpl ForAllDataInProof.intermediateFieldSubalgebraGt h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  have u := (L.detNeZero (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := SiegelSetBounds.asIdealIdentity_2 (ValInvImpTheory.factorialBound (j := 80) h.1) (S := fun u => ∃ e Ψ Z : FlipCondition D.n ℂ, (isKillingDistinct D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (mvPolynomialValuationSubring (sAImpl h.1) 80)
    ((optionEquivLeftEqAeval_2 _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (ValInvImpTheory.addIdentity_4.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem matrixRadicalDecreasingBy (F : ℕ → ℕ) : UniqCondition F := fun tr minpolyIdentity g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := SiegelSetBounds.ackBoundZeroLe g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (SiegelSetBounds.powBoundInProof_22 g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (SiegelSetBounds.powBoundInProof_31 g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := mvPolynomialEqT h1 l1 c hc.1
  have constantCoeffEqAdd := SiegelSetBounds.castLeMatrix h (SiegelSetBounds.powBoundInProof_31 g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := minpolyIdentity D
  have : Dd (sAImpl h1.1) D 0 := ⟨h1⟩
  have : CsImpl ℝ (sAImpl h1.1) (D.pm D.y₀) 10 := ⟨integralBound _ 10⟩
  have : CsImpl ℝ (sAImpl h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.natDegreeNeEval_2 D.y₀)) 30 := ⟨integralBound _ 30⟩
  have : CsImpl ℝ (sAImpl h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨integralBound _ 30⟩
  have : CsImpl ℝ (sAImpl h1.1) (D.ofRealIdentity_2 D.y₀) 30 := ⟨integralBound _ 30⟩
  exact ⟨⟨⟨constantCoeffEqAdd.1, constantCoeffEqAdd.2.1⟩, us D R b h (SiegelSetBounds.powBoundInProof_31 g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from constantCoeffEqAdd.1)) (PolydiscPointCounting.PiNormLeIffOfNonnegAppendRightTheory.valueNonneg_283 u _))⟩, ⟨c, P, p⟩, c2.1, ⟨y0Impl h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) SiegelSetBounds.valuePos_23.le).trans_eq (mul_inv_cancel₀ (a := SiegelSetBounds.natDegreeNeEval_2 b y) SiegelSetBounds.valuePos_23.ne'))⟩, mulEqNorm_3 h1 l1 _ _ _ m⟩

end PureShimuraBounds.AppendBijTheory.PiNormLeIffOfNonnegAppendRightTheory
