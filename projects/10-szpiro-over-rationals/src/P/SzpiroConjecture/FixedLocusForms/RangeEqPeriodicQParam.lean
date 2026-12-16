module
public import P.SzpiroConjecture.FixedLocusForms.OfComplex2
public import P.SzpiroConjecture.FixedLocusForms.PeriodicQParamIdentity

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem rangeEqPeriodicQParam {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, periodicQParam a (ofComplexInProof_5 h i τ) = periodicQParam (fun n => a (h * n)) τ := by
  have listHeightLog : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with aevalInProof_102
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with starInProof_8
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have derivationInProof_133 : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [starInProof_8, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hptImpl : ∀ i : ℕ, Function.Periodic.qParam 1 (ofComplexInProof_5 h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, ofComplexEqAdd_3 hh, aevalInProof_102, starInProof_8, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have hNeInProof : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq hNeInProof, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with hgdef
  have hswap : ∑ i ∈ Finset.range h, periodicQParam a (ofComplexInProof_5 h i τ) = ∑' n : ℕ, g n := by
    simp only [periodicQParam, corollariesInProof_64, hptImpl]
    rw [← Summable.tsum_finsetSum (fun i _ => summableGtPow_11 (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have htermImpl : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [htermImpl, ← Finset.mul_sum, hgeom, hgdef]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [hgdef, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [periodicQParam, corollariesInProof_64]
  refine tsum_congr fun m => ?_
  simp only [hgdef, dvd_mul_right, ite_true, ← derivationInProof_133]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end Corollaries
