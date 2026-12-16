import Mathlib
import P.ClassFieldTheory.LSeriesContinuation.ExpConjIdentity
import P.ClassFieldTheory.LSeriesContinuation.ExpIdentity
import P.ClassFieldTheory.LSeriesContinuation.ExpIdentity2

namespace DeductionImpl.LSeriesContinuation.AddSubmonoidIsFormCondition

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def invFunSupport (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def submoduleInProof_34 (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma coneEqSum (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    algebraicIndependentIdentity K A y z * exp (-((2 * Real.pi * conjIdentity K z b : ℝ) : ℂ) * I) =
      (∏ v, invFunSupport A y b v (z.1 v)) * ∏ w, submoduleInProof_34 y b w (z.2 w) := by
  simp only [invFunSupport, submoduleInProof_34, algebraicIndependentIdentity, conjIdentity]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

private lemma integrableInProof_15 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    Integrable (invFunSupport A y b v) := by
  by_cases h : v ∈ A
  · refine (integrableExp_4 (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [invFunSupport, h, ite_true]
  · refine (integrableExp_2 (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [invFunSupport, h, ite_false, one_mul]

omit [NumberField K] in
private lemma integrableSubmodule (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) : Integrable (submoduleInProof_34 y b w) :=
  integrableExp_3 (y w.1) (hy _) (b.2 w)

private lemma integralEqExp (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, invFunSupport A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [invFunSupport, h, ite_true]
    rw [expIdentity_144 (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [invFunSupport, h, ite_false, one_mul]
    rw [expIdentity_82 (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma submoduleEqExp (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, submoduleInProof_34 y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  expIdentity_131 (y w.1) (hy _) (b.2 w)

theorem integrableExp_5 (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    Integrable fun z ↦ algebraicIndependentIdentity K A y z * exp (-((2 * Real.pi * conjIdentity K z b : ℝ) : ℂ) * I) := by
  have h1 : Integrable (fun x : ({w : InfinitePlace K // w.IsReal} → ℝ) ↦ ∏ v, invFunSupport A y b v (x v)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun v ↦ integrableInProof_15 A y hy b v)
  have h2 : Integrable (fun u : ({w : InfinitePlace K // w.IsComplex} → ℂ) ↦ ∏ w, submoduleInProof_34 y b w (u w)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun w ↦ integrableSubmodule y hy b w)
  have h3 := h1.mul_prod h2
  simp_rw [coneEqSum]
  exact h3

theorem nrComplexPlacesIdentity (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    expConjIdentity K (algebraicIndependentIdentity K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        algebraicIndependentIdentity K A (fun v ↦ (y v)⁻¹) b := by
  have hexpImpl : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : expConjIdentity K (algebraicIndependentIdentity K A y) b =
      (∏ v, ∫ x, invFunSupport A y b v x) * ∏ w, ∫ u, submoduleInProof_34 y b w u := by
    unfold expConjIdentity
    simp_rw [coneEqSum]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, invFunSupport A y b v (x v)) (fun u ↦ ∏ w, submoduleInProof_34 y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ invFunSupport A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ submoduleInProof_34 y b w)] at this
    exact this
  rw [hL]
  simp only [integralEqExp A y hy b, submoduleEqExp y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [algebraicIndependentIdentity]
  rw [← hexpImpl, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end DeductionImpl.LSeriesContinuation.AddSubmonoidIsFormCondition
