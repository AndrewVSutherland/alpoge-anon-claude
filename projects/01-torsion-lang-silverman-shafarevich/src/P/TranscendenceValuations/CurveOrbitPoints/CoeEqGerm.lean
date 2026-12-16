import P.TranscendenceValuations.CurveOrbitPoints.MatrixDep
import P.TranscendenceValuations.CurveOrbitPoints.ProjectivizationRepNonzero
import P.TranscendenceValuations.CurveOrbitPoints.CardDistinct
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open FunctionFieldHeights (asIdealEqP PlaceImpl)
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ)
def ev (j : ℤ) (A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2) (n : ℕ) : Φ := aeval sumIffAeval (bind₁ (S.ι n j) (S.comapIffValuation_2 n A))
theorem powerSeriesEqAeval (j : ℤ) (c : S.AlgebraicClosureMvPolynomialCarrier) : idealIdentity Φ (ev S j (C c)) = idealIdentity Φ fun n => algebraMap AlgebraicClosureCarrier Φ (residueEqZero (c : Q) n) :=
  Germ.coe_eq.2 ((S.mvPolynomialIdentity_165 (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def addSubmonoidGerm (j : ℤ) : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2 →+* Germ filterInProof_6 Φ := RingHom.mk' ⟨⟨fun A => idealIdentity Φ (ev S j A), (powerSeriesEqAeval S j 1).trans (Germ.coe_eq.2
    ((germEqOne (K := AlgebraicClosureCarrier)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.mulEqVecMulVec A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.addIdentity_614 A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem gEqZero_2 (aevalDistinct_2 : SpanAdjoinCondition) {f} (hf : S.SubMembershipInlIdentityCondition f) (u : S.TendstoAtTopCondition_2) (j : ℤ) (d : ℕ) : ∀ᶠ n in filterInProof_6, ∀ G : addSubmonoidInProof AlgebraicClosureCarrier 2, G.IsHomogeneous d →
    aeval sumIffAeval (bind₁ (S.ι n j) G) = 0 → G = 0 := (factorialBound S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((aevalDistinct_2 AlgebraicClosureCarrier _ _ _ (S.degreeOfEqMinpoly n j)).1 G (SubfieldWittVectorCondition.totalDegreeEqM h n0).1).1
    (gEqZero_5 (h.aeval _ (S.degreeOfEqMinpoly n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.degreeOfEqMinpoly n j).hom.2.totalDegree (S.degreeOfEqMinpoly n j).prime.ne_zero] at this
  omega
theorem cEqZero_11 {r : ℕ} {A : Fin r → addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2} (h : LinearIndependent S.AlgebraicClosureMvPolynomialCarrier A) :
    ∀ᶠ n in filterInProof_6, ∀ c : Fin r → AlgebraicClosureCarrier, ∑ i, C (c i) * S.comapIffValuation_2 n (A i) = 0 → c = 0 := starIffHyperfilter fun c => by
  by_cases z : ∀ᶠ n in filterInProof_6, ∑ i, C (c n i) * S.comapIffValuation_2 n (A i) = 0
  swap
  · exact (filterInProof_14 z).mono fun _ a b => (a b).elim
  suffices ∀ i, idealIdentity AlgebraicClosureCarrier (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := isHomogeneousEqEval_4 (σ := Fin 3) (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (idealIdentity AlgebraicClosureCarrier fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : idealIdentity AlgebraicClosureCarrier (∑ i, (fun n => c n i) * residueEqZero (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q ((A i).coeff α))) = idealIdentity AlgebraicClosureCarrier 0 :=
    Germ.coe_eq.2 ((z.and (mvPolynomialEqCoeff_9 (τ := Fin 3) (K := AlgebraicClosureCarrier))).mono fun n a => by
      simpa [coeff_sum, SequenceOfBlowups_2.comapIffValuation_2, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, idealIdentity AlgebraicClosureCarrier (residueEqZero a) = a from germEqA] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end ProjectiveDynamics.CurveOrbitUltraproduct.U
