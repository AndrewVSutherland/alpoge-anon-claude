import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic.Hyperbolic.ZetaFrameTheory

open Arithmetic.Hyperbolic

variable {n N : ℕ}

theorem hasFDerivAtGtMvPolynomial (G : MvPolynomial (Fin N) ℂ) (y : Space N) :
    HasFDerivAt (fun z : Space N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : Space N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem fderivEqZero_13 (G : MvPolynomial (Fin N) ℂ) {χ : Space n → Space N}
    {y : Space n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : Space n) :
    evalLeUniv G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (hasFDerivAtGtMvPolynomial G (χ y)).comp y hχ.hasFDerivAt
  have h0Impl : HasFDerivAt (fun z => eval (χ z) G) (0 : Space n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : Space n →L[ℂ] ℂ => L v) (hG.unique h0Impl)
  simpa [evalLeUniv, dotProduct] using h1

theorem mvPolynomialIdentity_82 {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : Space N) :
    evalLeUniv G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [evalLeUniv, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem differentiableAtGtDerivation (Z : UniformlyEncardCondition n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (Space n)} {τ : Space n → ℂ} (hU : Z.IsOpenDifferentiableOnCondition U τ) {y : Space n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => derivationInProof_2 S (z, τ z) / eval z Z.metricStrictBound) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.metricStrictBound ≠ 0 := (hU.2.2 y hy).2
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : Space n => eval z P) y :=
    fun P => (hasFDerivAtGtMvPolynomial P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => derivationInProof_2 S (z, τ z)) y := by
    simp only [derivationInProof_2, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (logHeightLeFinrank _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((logHeightLeFinrank Z.metricStrictBound).fun_inv hd)

theorem fderivIdentity_34 {χ : Space n → Space N} {y : Space n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : Space n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end Arithmetic.Hyperbolic.ZetaFrameTheory
