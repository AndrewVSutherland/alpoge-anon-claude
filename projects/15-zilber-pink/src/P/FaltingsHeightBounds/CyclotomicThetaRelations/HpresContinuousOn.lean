module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition10
public import P.FaltingsHeightBounds.SiegelReduction.HliftZeroLocus
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Topology

private theorem evalGt_19 {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem rangeIdentity_67 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    mvPolynomialInProof_21 F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold mvPolynomialInProof_21
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem contDiffInProof_2 {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) := by
  simp_rw [rangeIdentity_67]
  exact ContDiff.sum fun i _ => ((evalGt_19 _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem mvPolynomialIdentity_258 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) (s, y)) (s, y) :=
    ((contDiffInProof_2 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, mvPolynomialInProof_21] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem finrankLeD {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : CoordMvPolynomialSepEqnData ι d) (hpres : 𝒢.EqnMonicCondition P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (hZImpl : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.imLmEqReLm (Φ w₀)) 𝒢.metricStrictBound ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have hcoords : ContDiff ℂ 1 𝒢.imLmEqReLm := contDiff_pi.2 fun j => evalGt_19 (𝒢.coord j)
  have hEvalEqEvalGt : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := evalGt_19 _
  have hAlgebraMapIdentity_23 : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have hNatDegreeLeG : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (hAlgebraMapIdentity_23.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.imLmEqReLm (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.imLmEqReLm (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.imLmEqReLm (Φ w₀)).comp Φ') w₀ :=
    ((hcoords.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hNatDegreeLeG
  set c' := (fderiv ℂ 𝒢.imLmEqReLm (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((hEvalEqEvalGt.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hNatDegreeLeG
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have hInjectiveEqBy_22 : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v hvImpl
    set G := fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 𝒢.eqn p.1 p.2 with hGdef
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((contDiffInProof_2 (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (hZImpl w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hvImpl,
      zero_apply] at h2
    rw [hGdef, mvPolynomialIdentity_258] at h2
    have hderImpl : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (hZImpl w₀ hw₀))
    have supportedInProof : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right hderImpl
    apply hinj
    rw [map_zero]
    funext i
    set matrixSubmoduleZMod := fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) p.1 p.2
    have hLe_48 : HasFDerivAt matrixSubmoduleZMod (fderiv ℂ matrixSubmoduleZMod (s₀, y₀)) (s₀, y₀) :=
      ((contDiffInProof_2 (n := 1) (𝒢.polynomialMvPolynomial_4 i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := hLe_48.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.metricStrictBound)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.metricStrictBound) s₀).comp c') w₀ :=
      (((evalGt_19 (n := 1) 𝒢.metricStrictBound).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 hNatDegreeLeG i)
    have heq : (fun w => eval (c w) 𝒢.metricStrictBound * Φ w i) =ᶠ[𝓝 w₀] fun w => matrixSubmoduleZMod (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w hWLeD hwV
      exact (hnum _ (hZImpl w hwV) hWLeD).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, hvImpl, supportedInProof, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) hInjectiveEqBy_22

public theorem hpresContinuousOn : IdealMvPolynomialCondition_65 := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hZImpl hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, hxO, hxZImpl, hxd⟩ := mem_closure_iff_nhds.1
    (hliftZeroLocus ι P h d 𝒢 hP hpres (hZImpl w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, injectiveInProof_271⟩, rfl⟩ := hsub ⟨hxZImpl, hxO⟩
  exact finrankLeD 𝒢 hpres Φ V w hV hwV hΦ injectiveInProof_271 hZImpl hxd

end Arithmetic.AbelianHeights
