module
public import P.BinaryFormInterpolation.RationalMapPullbacks.MonotoneSubmonoidEnd
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Continuous
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableMeasurableEquiv
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ maxNatDegree f g)

theorem stepIdentity_97 (ξ : MonotoneCharZeroCondition p M) (a : ℝ) :
    (monotoneSubmonoidEnd f g hfg hδ ξ).step a = submonoidEndValuationBound_2 f g hfg hδ (ξ.step a) := by
  simp [monotoneSubmonoidEnd]

theorem submonoidEndStepIdentityEq (ξ : MonotoneCharZeroCondition p M) (s : OnePoint (PrimeFieldClosure p)) :
    (monotoneSubmonoidEnd f g hfg hδ ξ).ringHomBound s = ξ.ringHomBound (onePointSubfield_5 f g s) := by
  ext a
  simp only [submonoidEnd.ringHomBound, stepIdentity_97]
  rfl

theorem matrixBound_266 (ξ : MonotoneCharZeroCondition p M) :
    (monotoneSubmonoidEnd f g hfg hδ ξ).matrixInProof_16 ≤ (maxNatDegree f g : ℝ≥0∞) * ξ.matrixInProof_16 := by
  simp only [submonoidEnd.matrixInProof_16, stepIdentity_97]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => mulBoundInProof_215 f g hfg hδ _

theorem neTopOfLeNeTopENNReal {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : (monotoneSubmonoidEnd f g hfg hδ ξ).MatrixSubmonoidEndCondition :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (matrixBound_266 f g hfg hδ ξ)

theorem mulBoundInProof_245 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : (monotoneSubmonoidEnd f g hfg hδ ξ).ringHomEqSupport ≤ maxNatDegree f g * ξ.ringHomEqSupport := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (matrixBound_266 f g hfg hδ ξ)
  simpa [submonoidEnd.ringHomEqSupport, ENNReal.toReal_mul] using h

theorem submonoidEndBound_14 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) (s : OnePoint (PrimeFieldClosure p)) (z : M.F) :
    (vAddElimVAdd f g s : ℝ) * submonoidEnd.isIntegralToSubring (onePointSubfield_5 f g s) z ξ ≤ submonoidEnd.isIntegralToSubring s ((vAddElimVAdd f g s : ℝ≥0) • z) (monotoneSubmonoidEnd f g hfg hδ ξ) := by
  have hl := OfLeAddMulLipschitzWithTheory.integrableStep_2 ξ (onePointSubfield_5 f g s) z
  have hr := OfLeAddMulLipschitzWithTheory.integrableStep_2 (monotoneSubmonoidEnd f g hfg hδ ξ) s ((vAddElimVAdd f g s : ℝ≥0) • z)
  have key : ∀ a, L2Filtration.stepInProof_9 (fun S => (vAddElimVAdd f g s : ℝ) * submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z S) ξ a =
      (vAddElimVAdd f g s : ℝ) * L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z) ξ a := by
    intro a
    simp only [L2Filtration.stepInProof_9]
    split_ifs <;> ring
  have hl' : Integrable (L2Filtration.stepInProof_9 (fun S => (vAddElimVAdd f g s : ℝ) * submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z S) ξ) :=
    (hl.const_mul (vAddElimVAdd f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (vAddElimVAdd f g s : ℝ) * submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z (⊤ : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) =
      submonoidEnd_2.isIntegralToSubring s ((vAddElimVAdd f g s : ℝ≥0) • z) (⊤ : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) := by
    rw [OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2, OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2, L2Filtration.mulIdentity_2]
    simp
  unfold submonoidEnd.isIntegralToSubring
  rw [← L2Filtration.mulIdentity_135, L2Filtration.stepIdentity_30 hl', L2Filtration.stepIdentity_30 hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := submonoidEndBound_16 f g hfg hδ (ξ.step a) s z
  simp only [L2Filtration.stepInProof_9, stepIdentity_97]
  split_ifs <;> linarith

include hfg hδ in
theorem elimVAddNeZero_2 (t : OnePoint (PrimeFieldClosure p)) : elimVAdd t (subfieldInProof_69 f) (subfieldInProof_69 g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (subfieldInProof_69 f) (subfieldInProof_69 g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (PrimeFieldClosure p)))
  have hF : (subfieldInProof_69 f).natDegree = f.natDegree := natDegree_map _
  have hG : (subfieldInProof_69 g).natDegree = g.natDegree := natDegree_map _
  have hdegImpl : (subfieldInProof_69 f).natDegree = 0 ∧ (subfieldInProof_69 g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have h0Impl : subfieldInProof_69 f = 0 := h0
      rw [h0Impl] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have h0Impl : subfieldInProof_69 g - C w * subfieldInProof_69 f = 0 := h0
      have errInProof_15 : subfieldInProof_69 g = C w * subfieldInProof_69 f := sub_eq_zero.1 h0Impl
      have hu : IsUnit (subfieldInProof_69 f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [errInProof_15, mul_comm]⟩
      have rEqZero := natDegree_eq_zero_of_isUnit hu
      refine ⟨rEqZero, ?_⟩
      rw [errInProof_15]
      exact Nat.le_zero.1 (rEqZero ▸ natDegree_C_mul_le w _)
  have : maxNatDegree f g = 0 := by
    unfold maxNatDegree
    rw [← hF, ← hG, hdegImpl.1, hdegImpl.2]
    rfl
  omega

include hfg hδ in
theorem polynomialFiniteSetOfIsRoot (t : OnePoint (PrimeFieldClosure p)) : (onePointSubfield_5 f g ⁻¹' {t}).Finite := by
  have hq := elimVAddNeZero_2 f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : PrimeFieldClosure p → OnePoint (PrimeFieldClosure p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : matrixIdentity_3 ((subfieldInProof_69 f).eval v) ((subfieldInProof_69 g).eval v) = t := hs
    show (elimVAdd t (subfieldInProof_69 f) (subfieldInProof_69 g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold matrixIdentity_3 at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold matrixIdentity_3 at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (subfieldInProof_69 g).eval v / (subfieldInProof_69 f).eval v = w := OnePoint.coe_injective hs'
        show (subfieldInProof_69 g - C w * subfieldInProof_69 f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem tendstoCofinite_4 : Tendsto (onePointSubfield_5 f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => polynomialFiniteSetOfIsRoot f g hfg hδ t

theorem matrixIdentity_761 (ξ : MonotoneCharZeroCondition p M) (u : M.F) :
    conePairing (submonoidEnd.coeffEqSupport _ u) (monotoneSubmonoidEnd f g hfg hδ ξ) = conePairing (submonoidEnd.coeffEqSupport _ u) ξ := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) (monotoneSubmonoidEnd f g hfg hδ ξ)
  have h2 := (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) ξ).comp (tendstoCofinite_4 f g hfg hδ)
  simp only [submonoidEndStepIdentityEq, submonoidEnd.zIdentity_3, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem unfoldMatrixIdentityEq_2 (ξ : MonotoneCharZeroCondition p M) : radius (monotoneSubmonoidEnd f g hfg hδ ξ) = radius ξ := by
  unfold monotoneSubmonoidEnd
  exact (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2

end ArtinLSeries.SubalgebraAbsoluteValueCondition
