import P.MilnorWoodMethod.HolomorphicFormNorms.Forms
import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem orderDistinct_2 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : CoeffCondition_2 k y) :
    aevalEqPolynomial y ≠ 0 ∧ (aevalEqPolynomial y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (aevalEqPolynomial y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (aevalEqPolynomial y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    orderIdentity_13 (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem polynomialDistinct_8 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : CoeffCondition_2 k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have hvImpl : ∀ i ∈ Finset.range (D.natDegree + 1), CoeffCondition_2 (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [aevalEqRange_2 y D.natDegree.lt_succ_self, coeffIdentity_43 (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) hvImpl (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, orderIdentity_13 ?_ h1⟩
  rw [aevalEqRange_2 y D.natDegree.lt_succ_self]
  exact sumMembership_28 (w := fun i => i * k) hvImpl fun i hi h => hlt i hi (by exact_mod_cast h)

theorem SubmoduleFinrankBoundCondition.aEqZero {ω : ℂ⸨X⸩} (h : SubmoduleFinrankBoundCondition φ 0 D ω) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [polynomialIdentity_6, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (polynomialDistinct_8 hk hφ h.1).1

theorem SubmoduleFinrankBoundCondition.regularIffCoeff {ω : ℂ⸨X⸩} (h : SubmoduleFinrankBoundCondition φ a D ω) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [polynomialIdentity_6] at h2
  obtain ⟨hd, hd'⟩ := orderDistinct_2 hk hφ
  obtain ⟨he, heImpl⟩ := polynomialDistinct_8 hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', heImpl] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end Arithmetic.MilnorWood.FormsL2Norm
