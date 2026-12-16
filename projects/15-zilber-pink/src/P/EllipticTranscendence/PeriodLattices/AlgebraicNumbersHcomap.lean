import Mathlib
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.IdealCondition
import P.EllipticTranscendence.PeriodLattices.CoeMcastModularForm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

open Polynomial UpperHalfPlane

noncomputable section

namespace ZeroNsmulMaxSynthPendingDepthTheory

theorem countableMatrix : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem countableInProof_13 (cpowNatInvPow : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) (N : ℕ) (x : ℂ) :
    {y | DiscriminantCondition N x y}.Countable := by
  have := countableMatrix
  by_cases h : ∃ mvPowerSeriesConstantCoeff_5 : ℍ, discriminantInProof mvPowerSeriesConstantCoeff_5 = x
  · obtain ⟨mvPowerSeriesConstantCoeff_5, inlInProof_57⟩ := h
    have hsub : {y | DiscriminantCondition N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => upperHalfPlaneOfComplex ((N : ℂ) * ((γ • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := cpowNatInvPow mvPowerSeriesConstantCoeff_5 τ (inlInProof_57.trans hx)
      refine ⟨γ, ?_⟩
      show upperHalfPlaneOfComplex ((N : ℂ) * ((γ • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', unfoldUpperHalfPlaneEq, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | DiscriminantCondition N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem sMembership (cpowNatInvPow : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) (matroidInProof_3 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | DiscriminantCondition N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := matroidInProof_3 N hN
  have hsetImpl : {y | DiscriminantCondition N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have hNeInProof : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | DiscriminantCondition N x y} := by
      rw [hsetImpl]
      ext y
      simp [h0]
    rw [this]
    exact countableInProof_13 cpowNatInvPow N x
  rw [hsetImpl]
  exact Polynomial.finite_setOfPred_isRoot hNeInProof

end ZeroNsmulMaxSynthPendingDepthTheory

theorem eqZeroOrPosAbsurd_6
    (complexInProof_24 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → DiscriminantCondition N (σ x) (σ y))
    (hcomapImpl : MvPolynomialAlgebraicNumbers) : IsAlgebraicCondition_5 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (notImPosUpperHalfPlane _ _)
  have hfin := ZeroNsmulMaxSynthPendingDepthTheory.sMembership JInvariantUnlikelyIntersections.J.periodPair_11 JInvariantUnlikelyIntersections.J.coeMcast N hN x
  have hIsIntegralIdentity : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra htrImpl
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := hcomapImpl (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y htrImpl m
    have hOneLeAlgebraMap : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : DiscriminantCondition N (σ x) (σ y) := complexInProof_24 (σ : ℂ →+* ℂ) N x y hxy
    rw [hOneLeAlgebraMap, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact hIsIntegralIdentity.restrictScalars ℚ

end

end JInvariantUnlikelyIntersections.C


namespace JInvariantUnlikelyIntersections.C

open Polynomial

noncomputable section

theorem supportBiUnion_2 : ModelSequenceOfBlowupsCondition_2 := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let rootsInProof_2 := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => rootsInProof_2.repr ⟨_, hmem i l⟩ j
  have rEqZero : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (rEqZero i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (rEqZero i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (rootsInProof_2 j : ℂ), Ψ, ?_, ?_⟩
  · exact rootsInProof_2.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (rootsInProof_2 j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, rootsInProof_2.repr ⟨_, hmem i l⟩ j • rootsInProof_2 j : W) : ℂ) := by rw [rootsInProof_2.sum_repr]
        _ = ∑ j, f i l j • (rootsInProof_2 j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, polynomialInProof_11, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end JInvariantUnlikelyIntersections.C


namespace JInvariantUnlikelyIntersections.C

open Polynomial UpperHalfPlane

noncomputable section

namespace ZeroNsmulMaxSynthPendingDepthTheory

theorem continuousGtEvalEval_2 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem algebraicClosureStrictBound (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem isOpenInProof_7 : IsOpen HsInProof := isOpen_lt continuous_const Complex.continuous_im

theorem convexInProof_2 : Convex ℝ HsInProof := by
  intro u hu v hvImpl a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := hvImpl
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem isOpenInProof_28 : ∀ s ⊆ HsInProof, IsOpen s → IsOpen (upperHalfPlaneOfComplex '' s) := by
  have han : AnalyticOnNhd ℂ upperHalfPlaneOfComplex HsInProof := (JInvariantUnlikelyIntersections.J.mulIdentityOfReal.1.1).analyticOnNhd isOpenInProof_7
  rcases han.is_constant_or_isOpen convexInProof_2.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.J.symOfApply (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [unfoldUpperHalfPlaneEq, hτ] at this
    simp at this
  · exact h

end ZeroNsmulMaxSynthPendingDepthTheory

theorem evalEvalPolynomial (hG : IsAlgebraicCondition_5) : PolynomialEvalEvalCondition_3 := by
  intro N hN Φ hΦ q b Ψ hb hdec
  subst hdec
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (upperHalfPlaneOfComplex u) (upperHalfPlaneOfComplex ((N : ℂ) * u)) (polynomialInProof_11 AlgebraicNumbersImpl (Ψ j))
    have hjc : ContinuousOn upperHalfPlaneOfComplex HsInProof := (JInvariantUnlikelyIntersections.J.mulIdentityOfReal.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) HsInProof HsInProof := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g HsInProof :=
      (ZeroNsmulMaxSynthPendingDepthTheory.continuousGtEvalEval_2 (polynomialInProof_11 AlgebraicNumbersImpl (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have hzeroImpl : ∀ u ∈ HsInProof, g u = 0 := by
      by_contra hNeInProof
      push Not at hNeInProof
      obtain ⟨u0, hu0, hg0⟩ := hNeInProof
      set s : Set ℂ := HsInProof ∩ g ⁻¹' {0}ᶜ with hs_defImpl
      have hs : IsOpen s := hcont.isOpen_inter_preimage ZeroNsmulMaxSynthPendingDepthTheory.isOpenInProof_7 isOpen_compl_singleton
      have hopen := ZeroNsmulMaxSynthPendingDepthTheory.isOpenInProof_28 s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (upperHalfPlaneOfComplex u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, hEvalEval_6, hWLeD⟩ := ZeroNsmulMaxSynthPendingDepthTheory.algebraicClosureStrictBound (upperHalfPlaneOfComplex u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball hWLeD
      have hPlaceIdentity_3 : 0 < u1.im := hu1
      have hMulIdentity_337 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : DiscriminantCondition N (upperHalfPlaneOfComplex u1) (upperHalfPlaneOfComplex ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 hPlaceIdentity_3, UpperHalfPlane.mk _ hMulIdentity_337, ?_, ?_, ?_⟩
        · simp only
        · rw [← unfoldUpperHalfPlaneEq, UpperHalfPlane.coe_mk]
        · rw [← unfoldUpperHalfPlaneEq, UpperHalfPlane.coe_mk]
      have hx1 : upperHalfPlaneOfComplex u1 ∈ algebraicClosure ℚ ℂ := hw ▸ hEvalEval_6
      have hy1 : upperHalfPlaneOfComplex ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := yMemAlgebraicClosure hG N _ _ hrel hx1
      have castAddCard := (hΦ _ _).2 hrel
      have hallImpl := (evalEvalIff AlgebraicNumbersImpl b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 castAddCard j
      apply hg1
      show evalEval (upperHalfPlaneOfComplex u1) (upperHalfPlaneOfComplex ((N : ℂ) * u1)) (polynomialInProof_11 AlgebraicNumbersImpl (Ψ j)) = 0
      have he := evalEvalEqAlgebraMap AlgebraicNumbersImpl ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [hallImpl, map_zero] at he
      exact he
    have h0 := hzeroImpl (τ : ℂ) τ.im_pos
    have isSymmInProof_33 : upperHalfPlaneOfComplex ((N : ℂ) * (τ : ℂ)) = discriminantInProof τ' := by rw [← hτ', unfoldUpperHalfPlaneEq]
    show evalEval (discriminantInProof τ) (discriminantInProof τ') (polynomialInProof_11 AlgebraicNumbersImpl (Ψ j)) = 0
    rw [← isSymmInProof_33, ← unfoldUpperHalfPlaneEq]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem algebraicNumbersHcomap
    (complexInProof_24 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → DiscriminantCondition N (σ x) (σ y))
    (hcomapImpl : MvPolynomialAlgebraicNumbers) : fEqFinrank :=
  algebraicNumbers_9 JInvariantUnlikelyIntersections.J.coeMcast supportBiUnion_2 (evalEvalPolynomial (eqZeroOrPosAbsurd_6 complexInProof_24 hcomapImpl))

end

end JInvariantUnlikelyIntersections.C

