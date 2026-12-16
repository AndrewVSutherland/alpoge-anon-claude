module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition3
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.DimCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MulOfNonnegConsEquivTheory

variable {g : ℕ}

private lemma cexpIdentity_9 {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ x : Fin M, cexp (2 * Real.pi * I * ((d : ℂ) * ((x : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM0Impl : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d : ℂ) / M) with hζ
  have htermImpl : ∀ x : Fin M,
      cexp (2 * Real.pi * I * ((d : ℂ) * ((x : ℕ) : ℂ) / M)) = ζ ^ (x : ℕ) := fun x => by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [htermImpl]
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) M]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have h1 : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      refine ⟨e, ?_⟩
      rw [he]
      push_cast
      field_simp
    simp [h1]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h2 : (d : ℂ) = M * e := by
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have hPowIdentity_17 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨d, by field_simp⟩
    rw [geom_sum_eq hζ1, hPowIdentity_17, sub_self, zero_div]

private lemma cexpEqPow {M : ℕ} (hM : 0 < M) (d : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (2 * Real.pi * I * ∑ j, (d j : ℂ) * ((b j : ℕ) : ℂ) / M) =
      if ∀ j, (M : ℤ) ∣ d j then (M : ℂ) ^ g else 0 := by
  classical
  have hprodImpl : ∀ b : Fin g → Fin M,
      cexp (2 * Real.pi * I * ∑ j, (d j : ℂ) * ((b j : ℕ) : ℂ) / M) =
        ∏ j, cexp (2 * Real.pi * I * ((d j : ℂ) * ((b j : ℕ) : ℂ) / M)) := fun b => by
    rw [← Complex.exp_sum, Finset.mul_sum]
  simp_rw [hprodImpl]
  rw [← Fintype.prod_sum (fun j (x : Fin M) =>
    cexp (2 * Real.pi * I * ((d j : ℂ) * ((x : ℕ) : ℂ) / M)))]
  simp_rw [cexpIdentity_9 hM]
  split_ifs with hd
  · rw [Finset.prod_congr rfl fun j _ => ite_eq_left_of_eq_true _ _ (eq_true (hd j))]
    simp
  · push Not at hd
    obtain ⟨j, hj⟩ := hd
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_of_eq_false _ _ (eq_false hj))

private lemma sumEqZero_16 {M : ℕ} (hM : 0 < M) {Φ : (Fin g → ℤ) → ℂ} (hΦ : Summable Φ)
    (h : ∀ a b : Fin g → Fin M,
      ∑' n, Φ (arithmeticAbelianHeights_100 M n a) * cexpInProof_11 M (arithmeticAbelianHeights_100 M n a) b = 0)
    (r : Fin g → ℤ) : ∑' m, Φ (r + ((M : ℤ) ^ 2) • m) = 0 := by
  classical
  have cardInProof_128 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMPos : (0 : ℤ) < M := by exact_mod_cast hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let a : Fin g → Fin M := fun j =>
    ⟨(r j % M).toNat, by
      have h1 := Int.emod_nonneg (r j) cardInProof_128
      have h2 := Int.emod_lt_of_pos (r j) hMPos
      omega⟩
  let k : Fin g → ℤ := fun j => r j / M
  have hr : ∀ j, (M : ℤ) * k j + ((a j : ℕ) : ℤ) = r j := fun j => by
    have h1 := Int.emod_nonneg (r j) cardInProof_128
    simp only [a, k, Int.toNat_of_nonneg h1]
    exact Int.mul_ediv_add_emod (r j) M
  have hInjOnEqBy_3 : Function.Injective fun n : Fin g → ℤ => arithmeticAbelianHeights_100 M n a := by
    intro n n' hn
    funext j
    have := congrFun hn j
    simp only [arithmeticAbelianHeights_100] at this
    exact mul_left_cancel₀ cardInProof_128 (by linarith)
  have hF : Summable fun n => Φ (arithmeticAbelianHeights_100 M n a) := hΦ.comp_injective hInjOnEqBy_3
  have hchar : ∀ (v : Fin g → ℤ) (b : Fin g → Fin M), ‖cexpInProof_11 M v b‖ = 1 := fun v b => by
    rw [cexpInProof_11, Complex.norm_exp]
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, re_sum, div_re, intCast_re, natCast_re,
      intCast_im, natCast_im, map_pow, normSq_natCast, zero_div, im_sum, zero_sub,
      Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self,
      false_or]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hreImpl : (v i : ℂ) * ((b i : ℕ) : ℂ) / (M : ℂ) ^ 2 =
        (((v i : ℝ) * ((b i : ℕ) : ℝ) / (M : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hreImpl, Complex.ofReal_im]
  have hsum : ∀ b : Fin g → Fin M,
      Summable fun n => Φ (arithmeticAbelianHeights_100 M n a) * cexpInProof_11 M (arithmeticAbelianHeights_100 M n a) b := fun b =>
    Summable.of_norm_bounded hF.norm fun n => by rw [norm_mul, hchar, mul_one]
  have key : ∑' n, Φ (arithmeticAbelianHeights_100 M n a) * (if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0)
      = 0 := by
    have h0 : ∑ b : Fin g → Fin M,
        cexp (-(2 * Real.pi * I * ∑ j, (r j : ℂ) * ((b j : ℕ) : ℂ) / (M : ℂ) ^ 2)) *
          ∑' n, Φ (arithmeticAbelianHeights_100 M n a) * cexpInProof_11 M (arithmeticAbelianHeights_100 M n a) b = 0 := by
      simp [h a]
    refine Eq.trans ?_ h0
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun b _ => (hsum b).mul_left _]
    congr 1
    funext n
    rw [← cexpEqPow hM (fun j => n j - k j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cexpInProof_11, mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [← mul_neg, ← Finset.sum_neg_distrib, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrj : (r j : ℂ) = M * k j + ((a j : ℕ) : ℂ) := by exact_mod_cast (hr j).symm
    rw [hrj]
    simp only [arithmeticAbelianHeights_100]
    push_cast
    field_simp
    ring
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ cardInProof_128 this
  have hsupp : Function.support (fun n : Fin g → ℤ => Φ (arithmeticAbelianHeights_100 M n a) *
      (if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0)) ⊆
        Set.range fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro n hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, funext fun j => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Int.mul_ediv_cancel' (hd j)]
      ring
    · exact absurd (by simp [hd]) hn
  rw [← hinj.tsum_eq hsupp] at key
  have htermImpl : ∀ m : Fin g → ℤ, Φ (arithmeticAbelianHeights_100 M (k + (M : ℤ) • m) a) *
      (if ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j then (M : ℂ) ^ g else 0) =
        (M : ℂ) ^ g * Φ (r + ((M : ℤ) ^ 2) • m) := fun m => by
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j =>
      ⟨m j, by simp⟩
    have hvImpl : arithmeticAbelianHeights_100 M (k + (M : ℤ) • m) a = r + ((M : ℤ) ^ 2) • m := by
      funext j
      simp only [arithmeticAbelianHeights_100, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hr j]
      ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd), hvImpl, mul_comm]
  simp_rw [htermImpl, tsum_mul_left] at key
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hMc)
theorem unfoldLtOfLtOfLe : DimConditionCondition_5 := by
  intro g c hc M hM
  unfold ThetaEmbeddingBounds.MatrixSiegelCondition_66
  intro τ hτ hred z
  have hM0Impl : 0 < M := lt_of_lt_of_le (Nat.succ_pos _) hM
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨l, hl, hopImpl⟩ := fderivDistinct hNeInProof
  refine hl (lEqZero_2 hc hM hτ hred z l fun r => ?_)
  refine sumEqZero_16 hM0Impl (summableExp_2 hM0Impl hτ z l) (fun a b => ?_) r
  have := fderivEqExp_2 hM0Impl hτ z l (a, b)
  rw [hopImpl (a, b)] at this
  exact this.symm

end Arithmetic.AbelianHeights
