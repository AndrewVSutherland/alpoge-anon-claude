module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma powEqZero_15 (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma finCasesEq_31 (U : SL(2, ℤ)) (h10Impl : U.1 1 0 = 0) (h01Impl : U.1 0 1 = 0)
    (h11Impl : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10Impl, h01Impl, h11Impl]

theorem traceIdentity_22 (c : ℕ) (U : SL(2, ℤ)) (hU : U • upperHalfPlane c = upperHalfPlane c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := powEqZero_15 U _ hU
  have hdetImpl : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have hscImpl := fun h10Impl h01Impl h11Impl => hns _ (finCasesEq_31 U h10Impl h01Impl h11Impl)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((upperHalfPlane c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [upperHalfPlane, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have hreImpl := congrArg Complex.re hq
    have himImpl := congrArg Complex.im hq
    simp [pow_two] at hreImpl himImpl
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * himImpl
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have hFormallyEtaleEqHfe : f - a = e := by exact_mod_cast hfe
    have ltTransPolynomialIdentityLt : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [ltTransPolynomialIdentityLt] at hreImpl
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have ha1Impl : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨ha1Impl, ha2Impl⟩ := ha1Impl
    obtain ⟨he1, he2Impl⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((upperHalfPlane c : ℍ) : ℂ) = Complex.I := by
      simp [upperHalfPlane, hc]
    rw [hz] at hq
    have hreImpl := congrArg Complex.re hq
    have himImpl := congrArg Complex.im hq
    simp [pow_two] at hreImpl himImpl
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (hscImpl he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end Corollaries
