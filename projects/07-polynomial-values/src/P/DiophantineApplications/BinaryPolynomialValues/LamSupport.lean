module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial Filter Topology

namespace IicMemNhdsTendstoRpowNegAtTopTheory

theorem aevalEqSupport_2 (g : BinaryPolynomial) (u v : ℝ) :
    aeval ![u, v] g = ∑ m ∈ g.support, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two]

theorem polynomialEqSupport_10 (g : BinaryPolynomial) (lam ν : ℚ) (x : ℝ) :
    Polynomial.aeval x (cardGt_3 g lam ν) =
      ∑ m ∈ g.support.filter (fun m => wt lam m = ν), (g.coeff m : ℝ) * x ^ m 0 := by
  simp [cardGt_3, map_sum, Polynomial.aeval_monomial]

theorem lamIdentity_85 (lam : ℚ) (m : Fin 2 →₀ ℕ) : ((wt lam m : ℚ) : ℝ) = (lam : ℝ) * m 0 + m 1 := by
  simp only [wt]; push_cast; ring

theorem lamIdentity_138 {v : ℝ} (hvImpl : 0 < v) (lam : ℚ) (m : Fin 2 →₀ ℕ) :
    (v ^ (lam : ℝ)) ^ m 0 * v ^ m 1 = v ^ ((wt lam m : ℚ) : ℝ) := by
  rw [lamIdentity_85, Real.rpow_add hvImpl, Real.rpow_mul_natCast hvImpl.le, Real.rpow_natCast]

theorem evalLeCoeff {v : ℝ} (hvImpl : 0 < v) (u : ℝ) {lam ν : ℚ} {m : Fin 2 →₀ ℕ} (h : wt lam m = ν) :
    v ^ (ν : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0 = u ^ m 0 * v ^ m 1 := by
  have hp : 0 < (v ^ (lam : ℝ)) ^ m 0 := pow_pos (Real.rpow_pos_of_pos hvImpl _) _
  rw [← h, ← lamIdentity_138 hvImpl, div_pow]
  field_simp

theorem lamRpowPosOfPos {u v A : ℝ} (hvImpl : 0 < v) {lam : ℚ} (hu : |u| ≤ A * v ^ (lam : ℝ))
    (m : Fin 2 →₀ ℕ) :
    |u ^ m 0 * v ^ m 1| ≤ |A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ) := by
  have hl : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos hvImpl _
  have hA : 0 ≤ A := by
    by_contra hA
    have : A * v ^ (lam : ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 hA) hl
    linarith [abs_nonneg u]
  rw [← lamIdentity_138 hvImpl, abs_mul, abs_pow, abs_pow, abs_of_pos hvImpl, abs_of_nonneg hA, ← mul_assoc,
    ← mul_pow]
  gcongr

theorem supportBound_4 (g : BinaryPolynomial) (lam ν : ℚ) (A ε : ℝ) (hε : 0 < ε)
    (hwt : ∀ m ∈ g.support, wt lam m ≤ ν) :
    ∀ᶠ v : ℝ in atTop, ∀ m ∈ g.support.filter (fun m => wt lam m ≠ ν),
      (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) ≤ ε := by
  refine (eventually_all_finset _).2 fun m hm => ?_
  have hlt : wt lam m < ν :=
    lt_of_le_of_ne (hwt m (Finset.mem_filter.1 hm).1) (Finset.mem_filter.1 hm).2
  have hd : 0 < (ν : ℝ) - ((wt lam m : ℚ) : ℝ) := by
    rw [sub_pos]; exact_mod_cast hlt
  have ht := (tendsto_rpow_neg_atTop hd).const_mul (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iic_mem_nhds hε)] with v hvImpl
  simpa [neg_sub] using hvImpl

end IicMemNhdsTendstoRpowNegAtTopTheory

open IicMemNhdsTendstoRpowNegAtTopTheory in
theorem lamSupport : BinaryPolynomialLamCondition := by
  classical
  intro g lam ν A η hwt hη
  set L := g.support.filter (fun m => wt lam m ≠ ν) with hL
  set ε : ℝ := η / (L.card + 1) with univErase_21
  have hε : 0 < ε := by positivity
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 (supportBound_4 g lam ν A ε hε hwt)
  refine ⟨max c₀ 1, le_max_right _ _, fun u v hu hvImpl => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) hvImpl
  have hv0Impl : 0 < v := by linarith
  have finsuppSingle_53 := hc₀ v (le_trans (le_max_left _ _) hvImpl.le)
  have hdiff : aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (cardGt_3 g lam ν) =
      ∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
    rw [aevalEqSupport_2, polynomialEqSupport_10,
      ← Finset.sum_filter_add_sum_filter_not g.support (fun m => wt lam m = ν), Finset.mul_sum]
    have htop : ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          v ^ (ν : ℝ) * ((g.coeff m : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0)
        = ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← evalLeCoeff hv0Impl u (Finset.mem_filter.1 hm).2]
      ring
    rw [htop]
    ring
  rw [hdiff]
  have htermImpl : ∀ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| ≤ ε * v ^ (ν : ℝ) := by
    intro m hm
    have hb := finsuppSingle_53 m hm
    have hsplit : v ^ ((wt lam m : ℚ) : ℝ) = v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
      rw [← Real.rpow_add hv0Impl]; ring_nf
    have hpos : 0 ≤ v ^ (((wt lam m : ℚ) : ℝ) - ν) := (Real.rpow_pos_of_pos hv0Impl _).le
    have hPowEqRpowPosOfPos_5 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos hv0Impl _).le
    calc |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
        = |(g.coeff m : ℝ)| * |u ^ m 0 * v ^ m 1| := abs_mul _ _
      _ ≤ |(g.coeff m : ℝ)| * (|A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (lamRpowPosOfPos hv0Impl hu m) (abs_nonneg _)
      _ ≤ (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
          rw [hsplit]; nlinarith [mul_nonneg hpos hPowEqRpowPosOfPos_5]
      _ ≤ ε * v ^ (ν : ℝ) := mul_le_mul_of_nonneg_right hb hPowEqRpowPosOfPos_5
  calc |∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
      ≤ ∑ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ L, ε * v ^ (ν : ℝ) := Finset.sum_le_sum htermImpl
    _ = L.card * ε * v ^ (ν : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ η * v ^ (ν : ℝ) := by
        have hPowEqRpowPosOfPos_5 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos hv0Impl _).le
        have hc : (L.card : ℝ) * ε ≤ η := by
          rw [univErase_21, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hc hPowEqRpowPosOfPos_5

end Arithmetic.Deduction.BinaryValues
