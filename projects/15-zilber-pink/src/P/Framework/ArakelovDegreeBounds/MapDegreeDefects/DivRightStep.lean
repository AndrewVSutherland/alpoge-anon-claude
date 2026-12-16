module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.InfLeOfRightLeInfLeOfLeftLe
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.WordSupInfLeAssocOfLe
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem supportMonomialIff {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {R : ℕ} :
    StepLogCondition y 1 R ↔ BinaryForms.IsIntegerStepWithin y R := by
  simp only [StepLogCondition, BinaryForms.IsIntegerStepWithin, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem StepLogCondition.box {L : Type} [CompleteRankLattice L] {y z : L2Filtration L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R)
    (hz : StepLogCondition z δ R') : StepLogCondition (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [StepLogCondition.stepEqConv hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, L2Filtration.stepEqIcc]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [L2Filtration.stepEqIcc, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem StepLogCondition.stepEqIcc {L : Type} [CompleteRankLattice L] {y z : L2Filtration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R)
    (hz : StepLogCondition z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [StepLogCondition.stepEqConv hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem StepLogCondition.stepEqIoc {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.coneIdentity_11 a))).trans
    (integralEqSum_2 hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem scalarColumnImageNonneg (y z : A.M.F) : 0 ≤ A.scalarColumnImage ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def relGrpOver_9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓
      z.step (c - a)))

private theorem scalarColumnImageEqToReal (y z : A.M.F) : A.scalarColumnImage ℓ y z = ∫ c, (relGrpOver_9 ℓ y z c).toReal := rfl

private theorem stepIdentitySupIdentityEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relGrpOver_9 ℓ y' z' c = relGrpOver_9 ℓ y z (θ c) := by
  simp only [relGrpOver_9, hy, hz, h, L2Filtration.stepIdentity_34 θ hφ hy hz h]
  exact supIdentity_10 (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.realize ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem scalarColumnImageEqIoc_2 (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    A.scalarColumnImage ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop ℓ).toReal := by
  have hY := hy.stepEqTop_3 hδ le_rfl
  have hZImpl := hz.stepEqTop_3 hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integralEqSum_2 hδ (fun i => ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).adjoinEqTop ℓ).toReal) _ fun i hi => ?_)
  · rw [StepLogCondition.stepEqConv hδ hy hz, InrInlCondition_3.adjoinEqTop, convIdentity]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.relBound _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, convEqIcc]; simp only [Function.comp_def, hz.stepIdentity_27 hδ c]
    · refine ((A.realize ℓ).mono (StepLogCondition.stepBoundInProof_11 hδ hy c a)).trans ?_
      rw [hz.stepIdentity_27 hδ c, comapMatrixEq]
      exact (NumberFieldFinrankCondition_10.subLeConv (monotoneSubCompAntitoneGt hY.1) (monotoneSubCompAntitoneGt hZImpl.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [InrInlCondition_3.adjoinEqTop, convIdentity, (A.pl ℓ).T.rel_eq_zero_of_le, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (hZImpl.2.symm.trans_le (hZImpl.1.anti (by omega)))
    rw [convEqIcc]
    refine ((A.realize ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [NumberFieldFinrankCondition_10.convEqBot hZImpl.1 (by omega), subEqBot]
    exact bot_le

private theorem convEqRel (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (i : ℤ) :
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop ℓ = (A.pl
        ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.realize ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [InrInlCondition_3.adjoinEqTop, convIdentity, convEqIcc, StepLogCondition.stepEqIcc hδ hy hz] <;> rfl

theorem scalarColumnImageIdentity_6 (y z : A.M.F) (c c' : ℝ) : A.scalarColumnImage ℓ (y.shift c) (z.shift c') = A.scalarColumnImage ℓ y
    z := by
  simp_rw [scalarColumnImageEqToReal, stepIdentitySupIdentityEq ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (L2Filtration.natAbsEqStep y c)
    (L2Filtration.natAbsEqStep z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (relGrpOver_9 ℓ y z x).toReal) (c + c')

theorem scalarColumnImageIdentity_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarColumnImage ℓ (ξ • y) (ξ • z) = ξ * A.scalarColumnImage ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, ← L2Filtration.constIdentity_2, scalarColumnImageEqIoc_2 ℓ one_pos StepLogCondition.aevalIff
      StepLogCondition.aevalIff]
  have hAevalIffEval : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [scalarColumnImageEqToReal, stepIdentitySupIdentityEq ℓ (OrderIso.divRight₀ (ξ : ℝ) hAevalIffEval) (OrderIso.divRight₀ (ξ : ℝ)
      hAevalIffEval).surjective
    (L2Filtration.stepBoundInProof hξ y) (L2Filtration.stepBoundInProof hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (relGrpOver_9 ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos hAevalIffEval, smul_eq_mul]

theorem scalarColumnImageEqIoc (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    A.scalarColumnImage ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.realize ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [scalarColumnImageEqIoc_2 ℓ hδ hy hz, convEqRel ℓ hδ hy hz]
end ArithmeticGaussianGeometry

namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
include d
open ArithmeticGaussianGeometry

private theorem convGtStep (δ R : ℝ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (i : ℤ) :
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ValuationCondition :=
  convValuationCondition d (fun j => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) i

private theorem hasSumGtScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz :
    StepLogCondition z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.scalarColumnImage ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((convGtStep d δ R xEqZero subringInProof_8 i).fin.summableGtToReal hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [scalarColumnImageEqIoc_2 ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem relDistinct_13 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) 
    (hz : StepLogCondition z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.realize ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← convEqRel ℓ hδ hy hz]
  exact (convGtStep d _ _ xEqZero subringInProof_8 i).fin.comapAtTop ℓ

theorem summableGtLog_2 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) 
    (hz : StepLogCondition z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.scalarColumnImage ℓ y z := by
  exact (hasSumGtScalarColumnImage d hδ xEqZero subringInProof_8 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem toRingHomEqFinrank (hδ : 0 < δ) (hR : δ ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz :
    StepLogCondition z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.IsStepGenerated S → A.IsStepGenerated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.scalarColumnImage ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := mulLeLog ((one_le_div hδ).2 hR)
  have hY := hy.stepEqTop_3 hδ le_rfl
  have hZImpl := hz.stepEqTop_3 hδ le_rfl
  have key := iocBound_2 d hY.1 hZImpl.1 hq (hY.2.trans hZImpl.2.symm) (fun j => ⟨xEqZero.2 _, subringInProof_8.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [NumberFieldFinrankCondition_10.conv] at key
  simp only [StepLogCondition.stepEqIcc hδ hy hz, (hasSumGtScalarColumnImage d hδ xEqZero subringInProof_8 hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end ArakelovDegree
end ArithmeticProofFramework
