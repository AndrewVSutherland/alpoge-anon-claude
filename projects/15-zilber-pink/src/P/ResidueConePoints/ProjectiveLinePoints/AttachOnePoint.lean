module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.RationalPointApproximation.RationalPointSteps.CastFin
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def logInProof_19 (w : PairMemDomUpperData L) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) : ℝ :=
  2 * E.sumR * (∑ v, w.heightImpl (E.z v) + w.algebraMapInProof * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))

private theorem valueNeZero_4 {K : Type} [Field K] (s : OnePoint K) : BinaryForms.homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [BinaryForms.homogeneousCoords]
  | coe a => simp [BinaryForms.homogeneousCoords]

private theorem supportMonomialNeZero_2 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (BinaryForms.homogeneousCoords s).1 * (BinaryForms.homogeneousCoords t).2 - (BinaryForms.homogeneousCoords s).2 * (BinaryForms.homogeneousCoords t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [BinaryForms.homogeneousCoords]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [BinaryForms.homogeneousCoords]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [BinaryForms.homogeneousCoords, sub_eq_zero] using hab

private theorem pairwiseGtMul (w : PairMemDomUpperData L) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid)
    (nd : Fin k → OnePoint (AlgebraicClosureZMod P)) (hnd : Function.Injective nd)
    (mulLeAdd : ∀ v, quantitativeInProof_3 (w.ι P hP) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial v' 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have hdetImpl : w.ι P hP (E.existsIsUnitFactorial v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hdetImpl
  have hx := mulLeAdd v
  have hy := mulLeAdd v'
  simp only [quantitativeInProof_3] at hx hy
  set a0 : AlgebraicClosureZMod P := w.ι P hP (E.existsIsUnitFactorial v 0 0)
  set a1 : AlgebraicClosureZMod P := w.ι P hP (E.existsIsUnitFactorial v 0 1)
  set b0Impl : AlgebraicClosureZMod P := w.ι P hP (E.existsIsUnitFactorial v' 0 0)
  set b1Impl : AlgebraicClosureZMod P := w.ι P hP (E.existsIsUnitFactorial v' 0 1)
  set x := BinaryForms.homogeneousCoords (nd v)
  set y := BinaryForms.homogeneousCoords (nd v')
  have hb : b0Impl ≠ 0 ∨ b1Impl ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hDistBound_9 : w.ι P hP (E.existsIsUnitFactorial v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hDistBound_9
    have e0 : w.ι P hP (E.existsIsUnitFactorial v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.existsIsUnitFactorial v' 0 1) = 0 := hcon.2
    rw [e0, e1] at hDistBound_9
    simp at hDistBound_9
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : b0Impl * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : b1Impl * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := supportMonomialNeZero_2 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have ha1Impl : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, ha1Impl] at hdetImpl
  simp at hdetImpl

open Classical in
theorem primesOnePoint (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (nd : Fin k → OnePoint (AlgebraicClosureZMod P)), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.polynomialIdentity P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : L × L), p ≠ 0 →
        radius ((E.h w.W.mass).fiber p) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.EvalGtNcardCondition (2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid,
      ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.polynomialIdentity P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : L × L), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radius ((E.h w.W.mass).fiber p) ^ 2 + 1 := by
  obtain ⟨evalInProof_2, hEvalGoodReduction, hsum, hred⟩ := w.algebraMapInProof_5.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (nd : Fin k → OnePoint (AlgebraicClosureZMod P)), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.polynomialIdentity P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : L × L), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          radius ((E.h w.W.mass).fiber p) ^ 2 + 2 * evalInProof_2 (w.pairNode P hP) := by
    intro P hP nd hnd mulLeAdd z hz s p hp
    let pr := w.pairNode P hP
    let E' : BinaryForms.Data (w.A.res P).M k :=
      { g := fun v => (E.existsIsUnitFactorial v).map (w.ι P hP)
        det := fun v => by rw [detEqOne _ _ (E.one v)]; exact one_ne_zero
        pairwise_point_ne := fun v v' hvv' => discrBase _ (pairwiseGtMul w E P hP nd hnd mulLeAdd hvv')
        z := fun v => w.resInProof pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.polynomialIdentityIffValuation hP]; exact w.supportMonomialPolynomialIdentity hP (E.int v) }
    have hEImpl : E.ResCondition pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s = E'.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s) := by
      refine singleLeSumZeroLeEq (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := mulLeAdd v
        simp only [quantitativeInProof_3] at this
        simp only [BinaryForms.Data.natDegreeNeEval, E', Matrix.map_apply]
        exact this
      · intro v
        show w.resInProof pr (E.z v) = z (nd v)
        rw [hz v, w.polynomialIdentityIffValuation hP]
    rw [h1]
    exact (hred pr E' hEImpl).1 p (BinaryForms.homogeneousCoords s) hp (valueNeZero_4 s)
  refine ⟨fun P hP nd hnd mulLeAdd z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd mulLeAdd z hz s p hp]
    linarith [hEvalGoodReduction (w.pairNode P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then evalInProof_2 (w.pairNode P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact hEvalGoodReduction _
      · exact le_rfl
    set ddImpl : ℝ := (Fintype.card w.D : ℝ) with hdd
    have hLogEqBy_10 : ∑ P ∈ ω.S, g P * Real.log P ≤ ddImpl * logInProof_19 w E := by
      let pa : ω.S → valuationSubringInProof L := fun P => w.pairNode P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have hkeyImpl : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = ddImpl * (evalInProof_2 (pa P) * w.logCard (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 P.2)
        have hPowerSeriesIdentity_4 : ddImpl ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [hdd]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = ddImpl * (a * (l / ddImpl)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, ddImpl * (evalInProof_2 (pa P) * w.logCard (pa P)) := Finset.sum_congr rfl hkeyImpl
        _ = ddImpl * ∑ r ∈ ω.S.attach.image pa, evalInProof_2 r * w.logCard r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ ddImpl * logInProof_19 w E := by
            have hPowerSeriesIdentity_4 : 0 ≤ ddImpl := by rw [hdd]; positivity
            gcongr
            exact hsum _
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω g hg0 (K := 1 / 2) (by norm_num) hLogEqBy_10)
      (le_of_eq (by ring)) ?_
    intro P _ hgPImpl hP nd hnd mulLeAdd z hz s p hp
    have hlt : evalInProof_2 (w.pairNode P hP) < 1 / 2 := by
      have := hgPImpl
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd mulLeAdd z hz s p hp]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
