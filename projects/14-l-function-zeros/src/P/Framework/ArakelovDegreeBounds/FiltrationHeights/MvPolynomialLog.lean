module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GaussianReal
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem logNonneg_38 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem sumIdentity_578 (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' hMap_8, (if hMap_8 = ℓ then (-1 : ℝ) else 0) * X hMap_8 = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem rNonneg (hy : StepLogCondition y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg RealValuedLattice.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : RealValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans A.mass
  rw [CompleteRankLattice.val_bot, hm] at h
  exact one_ne_zero h

theorem integrableGtDeg (h : A.IsFiniteStepGenerated y) : Integrable fun a => d.deg (y.step a) :=
  L2Filtration.integrableGtStep_3 h.1 (fun S => d.deg S) d.degEqZero d.degEqZero_2
theorem valueNonneg_4 (h : A.IsFiniteStepGenerated y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem depEqOne : d.D 0 = 0 := by
  simp [D, L2Filtration.stepEqBot, apply_ite d.deg, degEqZero_2, degEqZero]
theorem degIdentity {S : A.M.Sub Unit} : d.D (L2Filtration.ofLatticeElement S) = -d.deg S := by
  have : (fun a => d.deg ((L2Filtration.ofLatticeElement S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [L2Filtration.stepEqBot_2, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, degEqZero_2]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, degEqZero]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem actNatAbsEq (g : renamingGroup MixedAlphabetIndex) (h : A.IsFiniteStepGenerated y) : d.D (A.toGaussianGeometry.actFiltration g y) = d.D y := by
  simp only [D, GaussianGeometry.stepEqAct, d.act g _ (h.2 _)]
theorem natAbsEqMul_2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).shift c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).shift c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul', depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2Filtration.stepBoundInProof hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem mulIdentity_24 (h : A.IsFiniteStepGenerated y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.discretize δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := L2Filtration.inlBoundLeStep h.1 hδ (fun S => -d.deg S) (by simp [degEqZero]) (by simp [degEqZero_2])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem negLeNegIntegralMonoLe (h : A.IsFiniteStepGenerated y) (a : ℝ≥0) : d.D (y.truncate a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.integrableGtDeg h) (d.integrableGtDeg (h.inlConditionLeDist a)) fun b => ?_
  simp only [L2Filtration.stepIdentity]
  split_ifs <;> simp [degEqZero_2, degEqZero, d.nonpos _ (h.2 b)]
theorem atTopInProof_17 : ∀ᶠ C in atTop, d.InlBoundCondition C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gaussianRealInProof) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toGaussianGeometry.normIdentity hx).2 ▸ valueNonneg _
  have hstepImpl : ∀ b, (((A.F x).discretize δ θ hδ).truncate a).step b = ⊤ ∨ (((A.F x).discretize δ θ hδ).truncate a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).discretize δ θ hδ).truncate a).step b = (A.F x).step b' := by
    intro b
    simp only [L2Filtration.stepIdentity, L2Filtration.inlBoundEqStep]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.IsFiniteStepGenerated (((A.F x).discretize δ θ hδ).truncate a) := ⟨L2Filtration.rangeInlBound _ θ hδ a, fun b => by
    rcases hstepImpl b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [ArithmeticGaussianGeometry.subInProof_24, ArithmeticGaussianGeometry.subInProof_21, ArithmeticGaussianGeometry.submoduleSystemGen ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).discretize δ θ hδ).truncate a) ≤
      ∫ b, (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.integrableGtDeg fin).neg ((integrableGtPow hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases hstepImpl b with e | e | ⟨b', hb, e⟩
    · rw [e, degEqZero_2, neg_zero]
      exact hpos
    · rw [e, degEqZero, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toGaussianGeometry.stepEqNorm hx] at h1
      have h2 := binEntropyLeGaussianReal hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, integralEqMul hs] at hle
  rw [(A.toGaussianGeometry.normIdentity hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem measureInProof_4 : ∀ᶠ C in atTop, d.LogPrimesLogCondition C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.stepBoundInProof_10 hδ hR xEqZero subringInProof_8 hy hz (fun S => d.deg S) d.degEqZero d.degEqZero_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (logNonneg_38 ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBoundInProof hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [primesLog, D]
  linarith

include d in
theorem scalarColumnImageBound_3 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).integralIdentity n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.scalarColumnImage ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.stepBoundInProof_10 hδ (le_max_right R δ) xEqZero subringInProof_8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.grpOverPrimes ℓ S n) (ArithmeticGaussianGeometry.subEqZero_5 ℓ n) (ArithmeticGaussianGeometry.subEqZero_4 ℓ hn)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (1 / Real.log 2) (fun hMap_8 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [sumIdentity_578, mul_zero, sub_zero] at key
    rw [ArithmeticGaussianGeometry.stepIdentity_5 ℓ xEqZero.1 hn, ArithmeticGaussianGeometry.stepIdentity_5 ℓ subringInProof_8.1 hn,
      ArithmeticGaussianGeometry.stepIdentity_5 ℓ (xEqZero.box subringInProof_8).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log hMap_8 := Real.log_le_log two_pos (by exact_mod_cast hMap_8.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [sumIdentity_578]
    linarith [ArithmeticGaussianGeometry.addBound_86 ℓ d hS hS' n]
include d in
theorem distLeScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (P : Nat.Primes) :
    dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2 ≤ 8 * R * A.scalarColumnImage P y z ∧
      conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ conePairing y z + 4 * R * A.scalarColumnImage P y z := by
  have hR := rNonneg hy
  have hl := mul_le_mul_of_nonneg_left (d.measureLeScalarColumnImage hδ xEqZero subringInProof_8 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := L2Filtration.distLeMeasure (ArithmeticGaussianGeometry.resInProof_11 P (StepLogCondition.box hδ hy hz)).existsComputableEffectiveCase
    (StepLogCondition.box hδ (ArithmeticGaussianGeometry.resInProof_11 P hy) (ArithmeticGaussianGeometry.resInProof_11 P hz)).existsComputableEffectiveCase
  have e1 := powEqMatrix y z
  have e2 := powEqMatrix (A.reduceFiltration P y) (A.reduceFiltration P z)
  rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at e2
  rw [ArithmeticGaussianGeometry.resIdentity_3] at h2
  constructor <;> linarith

variable (ν : CharZeroInjectiveCondition A) {S : A.M.Sub ι}
include d in
theorem valueNonneg_180 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) (n : A.X ℓ) :
    0 ≤ A.evalDistinctSupp ℓ t S n := by
  have hK : (A.pl ℓ).T.IsPure (A.realize ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥) := by
    rw [← ArithmeticGaussianGeometry.submoduleSystemIdentity_4]
    exact (A.isPure_and_localRank_eq_rank ℓ _).1
  have := (A.pl ℓ).T.submoduleSystemBound_2 (n := n.pt.1) t (A.isPure_and_localRank_eq_rank ℓ S).1 hK (A.isPure_and_localRank_eq_rank ℓ (ArithmeticGaussianGeometry.rationalImage t S)).1
    (A.map_realize_le ℓ t S) (ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable t S hS)) n.pt.2
  rw [← ArithmeticGaussianGeometry.submoduleSystemIdentity_4] at this
  simp only [ArithmeticGaussianGeometry.evalDistinctSupp, ArithmeticGaussianGeometry.grpOverPrimes, ArithmeticGaussianGeometry.localImageDefect]
  linarith
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.valueEqZero_742 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.evalDistinctSupp ℓ t S n = 0 := by
  simp [ArithmeticGaussianGeometry.evalDistinctSupp, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ h, ArithmeticGaussianGeometry.botIdentity_19 h, ArithmeticGaussianGeometry.subEqZero_5,
    ArithmeticGaussianGeometry.evalDistinctIdentity_6 ℓ h]
theorem integralIdentityEqEvalDistinct (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) :
    d.integralMapDegreeDefect S t = d.degSupp ν S - d.degSupp ν (restrictedKernel t S) - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.evalDistinctSupp ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.localImageDefect ℓ.1 t S) := by
  have h2 := (ArithmeticGaussianGeometry.summableGtLog (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [integralMapDegreeDefect, degSupp, ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.evalDistinctSupp, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem evalDistinctLeIntegralIdentity (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degSupp ν S - d.degSupp ν (restrictedKernel t S) - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ t S ≤
      d.integralMapDegreeDefect S t := by
  have hsum := ArithmeticGaussianGeometry.summableGtLog (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (logNonneg_38 ℓ) (by rw [ArithmeticGaussianGeometry.toRealIdentity]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.valueNonneg_180 ℓ t hS (ν.n ℓ)) (logNonneg_38 ℓ)
  simp only [ArithmeticGaussianGeometry.evalDistinctSupp, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [degSupp, integralMapDegreeDefect, ArithmeticGaussianGeometry.globalImageDefect] at h1 ⊢
  linarith
theorem trivEqDeg (S : A.M.Sub ι) : d.degSupp (CharZeroInjectiveCondition.triv A) S = d.deg S := by
  simp [degSupp, CharZeroInjectiveCondition.triv]
theorem trivIdentity (y : A.M.F) : d.suppLog (CharZeroInjectiveCondition.triv A) y = d.D y := by
  simp [suppLog, CharZeroInjectiveCondition.triv]
theorem subEqZero_9 : d.degSupp ν (⊥ : A.M.Sub ι) = 0 := by
  simp [degSupp, degEqZero, ArithmeticGaussianGeometry.subEqZero_5]
theorem subEqZero_11 : d.degSupp ν (⊤ : A.M.Sub ι) = 0 := by
  simp [degSupp, degEqZero_2, ArithmeticGaussianGeometry.subEqZero_4 _ (ν.integralIdentity _)]
theorem integralIdentityEqDeg [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.IsStepGenerated S) :
    d.integralMapDegreeDefect S t = d.degSupp ν S - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) := by
  simp [integralMapDegreeDefect, degSupp, ArithmeticGaussianGeometry.botIdentity_19 h, degEqZero, ArithmeticGaussianGeometry.evalDistinctIdentity_6 _ h, ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.toRealIdentity,
    ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse _ h]
theorem addIdentity_140 {S' : A.M.Sub κ} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.degSupp ν (directSumSubspace S S') = d.degSupp ν S + d.degSupp ν S' := by
  simp only [degSupp, d.directSum S S' hS hS', ArithmeticGaussianGeometry.addIdentity_266, mul_add, Finset.sum_add_distrib]
  ring
theorem supportMonomialEqSum_2 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) :
    d.degSupp ν (BinaryForms.piSubspace U) = ∑ j, d.degSupp ν (U j) := by
  simp only [degSupp, d.degIdentity_3 h, ArithmeticGaussianGeometry.sumIdentity_69, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem stepIdentity_41 (h : A.IsFiniteStepGenerated y) : d.suppLog ν y = -∫ a, d.degSupp ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.grpOverPrimes ℓ (y.step a) (ν.n ℓ) :=
    L2Filtration.integrableGtStep_3 h.1 (A.grpOverPrimes ℓ · (ν.n ℓ)) (ArithmeticGaussianGeometry.subEqZero_5 ℓ _) (ArithmeticGaussianGeometry.subEqZero_4 ℓ (ν.integralIdentity ℓ))
  simp only [suppLog, D, degSupp, ArithmeticGaussianGeometry.stepIdentity_5 _ h.1 (ν.integralIdentity _)]
  rw [integral_add (d.integrableGtDeg h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem iocIdentity_2 (h : A.IsFiniteStepGenerated y) {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) :
    d.suppLog ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degSupp ν (y.step i) := by
  rw [d.stepIdentity_41 ν h, (supportMonomialIff.2 hy).stepEqIoc one_pos _ (d.subEqZero_9 ν) (d.subEqZero_11 ν)
    (r := R) (by simp)]
  simp
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.iocIdentity_3 (ℓ : Nat.Primes) {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).integralIdentity n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.grpOverPrimes ℓ (y.step i) n := by
  have hm := supportMonomialIff.2 hy
  rw [ArithmeticGaussianGeometry.stepIdentity_5 ℓ (hm.finiteDimensionalFieldRange one_pos) hn,
    hm.stepEqIoc one_pos (fun S => A.grpOverPrimes ℓ S n) (ArithmeticGaussianGeometry.subEqZero_5 ℓ n) (ArithmeticGaussianGeometry.subEqZero_4 ℓ hn) (r := R) (by simp)]
  simp
theorem logBound_30 {C : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hR : δ ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    d.suppLog ν (y ⊞₂ z) ≤ d.suppLog ν y + d.suppLog ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have hc := (d.summableGtLog_2 hδ xEqZero subringInProof_8 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (logNonneg_38 ℓ) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.scalarColumnImageBound_3 hδ xEqZero subringInProof_8 hy hz ℓ _ (ν.integralIdentity ℓ)) (logNonneg_38 ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [suppLog, primesLog] at hb ⊢
  linarith
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.mvPolynomialEqSum_2 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.mvPolynomialInProof_4 u y z = ∑ ℓ ∈ s, A.logPadicValInt ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [ArithmeticGaussianGeometry.logPadicValInt, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).integralIdentityIdentity z z).2.2.2.1, GeometryPlace.valueEqZero_16, mul_zero]
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.mvPolynomialLog {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.mvPolynomialInProof_4 u y z| ≤ Real.log |(u : ℝ)| * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasSum_log_mul_padicValInt u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.logPadicValInt ℓ u y z| ≤ f ℓ * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := fun ℓ => by
    have logInProof_154 := ((A.pl ℓ).integralIdentityIdentity z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).integralIdentityIdentity z z).2.2.2.1] at logInProof_154
    have hb := (A.pl ℓ).distBound_13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
    rw [logInProof_154, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [ArithmeticGaussianGeometry.logPadicValInt, abs_mul, abs_of_nonneg (logNonneg_38 ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (logNonneg_38 ℓ)).trans_eq (by ring)
  rw [ArithmeticGaussianGeometry.mvPolynomialEqSum_2 hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end ArakelovDegree
end ArithmeticProofFramework
