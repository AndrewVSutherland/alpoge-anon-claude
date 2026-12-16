module
public import P.FaltingsHeightBounds.SiegelReduction.IdealMvPolynomialCondition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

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

private theorem wIdentity_30 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (oneLeExpExp : mvPolynomialInProof_21 F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → mvPolynomialInProof_21 F p.1 p.2 = 0 →
      mvPolynomialInProof_21 F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2 with hGdef
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((contDiffInProof_2 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have hderImpl : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) oneLeExpExp
  have hInjectiveEqBy_4 : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [hGdef, mvPolynomialIdentity_258] at h2
    simp [(mul_eq_zero.1 h2).resolve_right hderImpl]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective hInjectiveEqBy_4
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (contDiffInProof_2 F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 hq0Impl => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans hq0Impl.symm)

public theorem hpresHdisc : IdealMvPolynomialCondition_15 := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj hZImpl hdisc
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
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      hvImpl, supportedInProof, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) hInjectiveEqBy_22
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective hInjectiveEqBy_22
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have hCNotMemAdjoin : ContDiffAt ℂ 1 c w₀ := hcoords.contDiffAt.comp w₀ hAlgebraMapIdentity_23
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    hCNotMemAdjoin.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, hIsUnitEqBy⟩ := wIdentity_30 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (hZImpl w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound) (Φ w₀) :=
    ((evalGt_19 (n := 1) 𝒢.metricStrictBound).continuous.comp hcoords.continuous).continuousAt
  refine ⟨((fun x => (𝒢.imLmEqReLm x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.imLmEqReLm ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0},
    inter_mem (inter_mem
      ((hcoords.continuous.prodMk hEvalEqEvalGt.continuous).continuousAt.preimage_mem_nhds hW)
      (hcoords.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨hxZImpl, ⟨hxW, hxNImpl⟩, hxd⟩
  obtain ⟨w, ⟨hwV, hWBound⟩, algebraMapInProof_149⟩ := hxNImpl
  have hpq := hIsUnitEqBy _ hxW _ hWBound algebraMapInProof_149.symm (hF x hxZImpl) (hF _ (hZImpl w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have hAlgebraMapEqBy_9 : 𝒢.imLmEqReLm (Φ w) = 𝒢.imLmEqReLm x := algebraMapInProof_149
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x hxZImpl hxd).2 i
  have e2 := (hnum (Φ w) (hZImpl w hwV) (hAlgebraMapEqBy_9 ▸ hxd)).2 i
  rw [hAlgebraMapEqBy_9, ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end Arithmetic.AbelianHeights
