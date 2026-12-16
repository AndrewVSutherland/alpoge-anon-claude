import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.CosExpRe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem iteratedPreimage (h0 : J0Impl) (hd : NormedAddCommGroupNormedSpace_14) (a : ℝ) :
    ∃ D, idealInProof_3 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (continuousLinearMapUnivIdentity * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (univIdentity_2 z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (univIdentity_2 z).re * (univIdentity_2 z).re + (univIdentity_2 z).im * (univIdentity_2 z).im
  have hContinuousIdentity_21 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt hContinuousIdentity_21 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le hContinuousIdentity_21 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have InjOnSubmoduleCondition : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have NormedAddCommGroupNormedSpace_4 : ∀ z ∈ K, z ∈ JInvariantUnlikelyIntersections.HsInProof := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn univIdentity_2 K :=
    fun z hz => ((h0.1 z (NormedAddCommGroupNormedSpace_4 z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have b1Impl := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (b1Impl.mul b1Impl)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := idealMembership_2 hO (ch.mono InjOnSubmoduleCondition)
  have hP2InProof : U ⊆ JInvariantUnlikelyIntersections.HsInProof := fun z hz => NormedAddCommGroupNormedSpace_4 z (InjOnSubmoduleCondition hz.1)
  have hinj : InjOn univIdentity_2 U := fun z hz w hw e => IdealCondition.inj h0 hz.1.2 hw.1.2 (by
    have k1Impl := abs_lt.1 hz.1.1
    have k2Impl := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have n2Impl : ∀ z ∈ U, univIdentity_2 z ≠ 0 := fun z hz => (logHeightLeFinrank_2 h0 hz.1.2.le).2.2.1
  have toNNRealSubmodule : ∀ z ∈ U, continuousLinearMapInProof z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := evalMemMul h0 hz.1.2.le
    have s0 := (logHeightLeFinrank_2 h0 hz.1.2.le).1
    have q := normLePow_10 hz.1.2.le
    have k := subLeNorm_2 a3
    have tendstoGtAtTop : eRImpl z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero tendstoGtAtTop (pow_ne_zero 3 s0)
  have pre := mvPolynomialInProof_531 h0 hd hU hP2InProof hinj n2Impl toNNRealSubmodule
  have valuationLeFinrank : (univIdentity_13 U).G ⊆ ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, addSubmonoidInProof (univIdentity_13 U) d f → addSubmonoidInProof ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) d f :=
    fun hf => NumberFieldIsCMCondition.up (C := univIdentity_13 U) (D := (univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) subset_rfl valuationLeFinrank hf
  have p2' : AddSubmonoidNormedAddCommGroup ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 1 univIdentity_2 := fun l => u (subInProof_7 U l)
  have hMvPolynomialIdentity_43 : AddSubmonoidNormedAddCommGroup ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 1 continuousLinearMapInProof := fun l => u (p3Impl U l)
  have primrecGtEncode : AddSubmonoidNormedAddCommGroup ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 1 mvPolynomialInProof_7 :=
    addSubmonoidIff_2.2 ⟨addSubmonoidInProof.gen (mem_insert _ _), addSubmonoidInProof.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨grImpl, gi⟩ := addSubmonoidIff_2.1 p2'
  obtain ⟨cardIdentity_2, existsEqNegOfNatSmul⟩ := addSubmonoidIff_2.1 primrecGtEncode
  obtain ⟨hr, -⟩ := addSubmonoidIff_2.1 (algebraMapEqPolynomial p2' (imCLMGt 0 c0))
  have hAddSubmonoidEqMono : addSubmonoidInProof ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 2 h := intermediateFieldGt (hr.mono (by norm_num)) (coeffEqSupport 2 _)
  have existsIsUnitFactorial_2 : addSubmonoidInProof ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 2 nn := (grImpl.mul grImpl).add (gi.mul gi)
  have c := existsValuationSubringAlgebraMap (O := O) (K := K) (h := h) (nn := nn) hK InjOnSubmoduleCondition ch cn
    (fun z hz k => matrixAckMembership h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have k1Impl : (univIdentity_2 z).re * (univIdentity_2 z).re + (univIdentity_2 z).im * (univIdentity_2 z).im ≤ R := hz.2
      have k2Impl := univIdentityBound h0 hz.1.2
      have k3 := matrixInProof_62 a hz.1.2 hz.1.1
      linarith)
  have logDetGt : ∀ z ∈ U, HasDerivAt mvPolynomialInProof_7 (continuousLinearMapUnivIdentity * modularFormEta z * (continuousLinearMapInProof z * mvPolynomialInProof_7 z * mvPolynomialInProof_7 z / 3)) z :=
    fun z hz => hasDerivAtMvPolynomial h0 (hP2InProof hz) (n2Impl z hz)
  have ex : matrixInProof_7 ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) := by
    refine ⟨fun z => continuousLinearMapInProof z * mvPolynomialInProof_7 z, fun z => mvPolynomialInProof_7 z * mvPolynomialInProof_7 z, fun z => univIdentity_2 z * univIdentity_2 z, (a : ℂ),
      ![fun z => (univIdentity_2 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).re, fun z => (univIdentity_2 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).im,
        fun z => (mvPolynomialInProof_7 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).re],
      algebraMapEqPolynomial hMvPolynomialIdentity_43 primrecGtEncode, algebraMapEqPolynomial primrecGtEncode primrecGtEncode, algebraMapEqPolynomial p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (hP2InProof hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (logDetGt z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((logDetGt z hz).differentiableAt.mul (logDetGt z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show addSubmonoidInProof _ 2 (fun z => (univIdentity_2 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).re)
        exact comapAlgebraMap_2 (fun z => by simp [Complex.mul_re]) ((grImpl.mul cardIdentity_2).add (gi.mul existsEqNegOfNatSmul))
      · show addSubmonoidInProof _ 2 (fun z => (univIdentity_2 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).im)
        exact comapAlgebraMap_2 (fun z => by simp [Complex.mul_im]; try ring) (intermediateFieldGt (gi.mul cardIdentity_2) (grImpl.mul existsEqNegOfNatSmul))
      · show addSubmonoidInProof _ 2 (fun z => (mvPolynomialInProof_7 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).re)
        exact comapAlgebraMap_2 (fun z => by simp [Complex.mul_re]) ((cardIdentity_2.mul cardIdentity_2).add (existsEqNegOfNatSmul.mul existsEqNegOfNatSmul))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, c3Impl⟩ := condImpl h0 a h1 h2
    obtain ⟨-, -, g0Impl, hc, -⟩ := logHeightLeFinrank_2 h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := ratFuncEqTop h0 h1
    have nW : ‖univIdentity_2 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (univIdentity_2 z * mvPolynomialInProof_7 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans nW.le
      · exact (Complex.abs_im_le_norm _).trans nW.le
      · show |(mvPolynomialInProof_7 z * (starRingEnd ℂ) (mvPolynomialInProof_7 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (c3Impl e).trans ?_
    have hg := (h0.1 z (hP2InProof hz)).2.2.2.2.2.1
    have hzt : HasDerivAt mvPolynomialInProof_7 (-((continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3)) * mvPolynomialInProof_7 z ^ 2)) z :=
      (logDetGt z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [fderivEqStarRingEnd hg hzt, fderivEqStarRingEnd_2 hg hzt, fderivEqStarRingEnd hzt hzt, starRingEndEqNorm_2]
    have valueEqZero_52 := mulLeStarRingEnd (d := continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3)) (e := e) hc
    have k : |-2 * ‖mvPolynomialInProof_7 z‖ ^ 2 * (continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).re| =
        2 * ‖mvPolynomialInProof_7 z‖ ^ 2 * |(continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖mvPolynomialInProof_7 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', eD⟩ := fderivEqMul h0 hd pre (by norm_num) hAddSubmonoidEqMono existsIsUnitFactorial_2 (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [eD]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, univIdentityPos h0 a hz.1 hz.2⟩

end IdealCondition

open IdealCondition in
theorem submoduleMatrixIdealCondition_2 : J0Impl → submoduleMatrix_9 → NormedAddCommGroupNormedSpace_14 → IdealCondition := fun h0 _ hd a => iteratedPreimage h0 hd a

end

end ModularRelationBounds.K
