import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity.CardFinsuppAntidiagNatEqTheory
open Hyperbolic (Space)

def univImage_6 (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range N).biUnion fun t => Finset.univ.finsuppAntidiag t

theorem univImageIffSum {d N : ℕ} (α : Fin d →₀ ℕ) : α ∈ univImage_6 d N ↔ ∑ i, α i < N := by
  simp [univImage_6, Finset.mem_finsuppAntidiag]

theorem univImageEqRange (d N : ℕ) :
    (univImage_6 d N).card = ∑ t ∈ Finset.range N, d.multichoose t := by
  unfold univImage_6
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h h'
    rw [Finset.mem_finsuppAntidiag] at h h'
    exact htt' (h.1.symm.trans h'.1)

theorem powLeFactorial_6 (d N : ℕ) (hd : 0 < d) :
    N ^ d ≤ d.factorial * (univImage_6 d N).card := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases N with _ | M
  · simp
  rw [univImageEqRange]
  have hsum : ∑ t ∈ Finset.range (M + 1), (k + 1).multichoose t = (M + k + 1).choose (k + 1) := by
    rw [← Nat.sum_range_add_choose]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.multichoose_eq, show k + 1 + t - 1 = t + k by omega, Nat.choose_symm_add]
  rw [hsum, show M + k + 1 = M + (k + 1) by omega, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial (M + 1) (k + 1)

def arithmeticInProof_138 {d : ℕ} (α : Fin d →₀ ℕ) (z : Space d) : ℂ := ∏ i, z i ^ α i

theorem sumIdentity_437 {d : ℕ} (α : Fin d →₀ ℕ) (t : ℂ) (v : Space d) :
    arithmeticInProof_138 α (t • v) = t ^ (∑ i, α i) * arithmeticInProof_138 α v := by
  simp only [arithmeticInProof_138, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem valueEqZero_803 {d N : ℕ} (c : (Fin d →₀ ℕ) → ℂ)
    (hc : ∀ z : Space d, ∑ α ∈ univImage_6 d N, c α * arithmeticInProof_138 α z = 0) :
    ∀ α ∈ univImage_6 d N, c α = 0 := by
  classical
  set P : MvPolynomial (Fin d) ℂ := ∑ α ∈ univImage_6 d N, MvPolynomial.monomial α (c α) with hP
  have logHeightLeFinrank : ∀ z : Space d, MvPolynomial.eval z P = ∑ α ∈ univImage_6 d N, c α * arithmeticInProof_138 α z := by
    intro z
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hP0 : P = 0 := MvPolynomial.funext fun z => by rw [logHeightLeFinrank, hc, map_zero]
  intro α hα
  have h1 : P.coeff α = c α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [hα]
  rw [← h1, hP0]
  simp

theorem valueEqZero_525 {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (q : ι → Polynomial ℂ)
    (hq : ∀ a d, N ≤ d → (q a).coeff d = 0) (h : ι → ℂ → ℂ) (E : ι → ι → ℂ → ℂ)
    (hh : ∀ b, ContinuousAt (h b) 0) (listHeightLog : ∀ b, h b 0 ≠ 0) (hE : ∀ a b, ContinuousAt (E a b) 0)
    (hE0 : ∀ a b, E a b 0 = if a = b then 1 else 0)
    (hb : ∀ b, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖h b t * ∑ a, E a b t * (q a).eval t‖ ≤ C * ‖t‖ ^ N) :
    ∀ a, q a = 0 := by
  have key : ∀ d, ∀ a, (q a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    by_cases hDLeN : N ≤ d
    · exact fun a => hq a d hDLeN
    push Not at hDLeN
    have hdvd : ∀ a, Polynomial.X ^ d ∣ q a := fun a =>
      Polynomial.X_pow_dvd_iff.mpr fun d' hd' => ih d' hd' a
    choose r hr using hdvd
    have hcoeff : ∀ a, (q a).coeff d = (r a).eval 0 := by
      intro a
      rw [hr a, Polynomial.coeff_X_pow_mul']
      simp [Polynomial.coeff_zero_eq_eval_zero]
    intro b
    rw [hcoeff b]
    obtain ⟨C, hC⟩ := hb b
    set S : ℂ → ℂ := fun t => ∑ a, E a b t * (r a).eval t with hS
    have hTendstoIdentity_21 : Tendsto S (𝓝 0) (𝓝 (S 0)) :=
      tendsto_finsetSum _ fun a _ => (hE a b).tendsto.mul ((r a).continuous.tendsto 0)
    have hS0 : S 0 = (r b).eval 0 := by
      simp only [hS, hE0]
      simp
    have hTendstoIdentity_5 : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 (h b 0 * S 0)) :=
      ((hh b).tendsto.mul hTendstoIdentity_21).mono_left nhdsWithin_le_nhds
    have hpos : 0 < N - d := Nat.sub_pos_of_lt hDLeN
    have hTendstoGtRange : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℂ => C * ‖t‖ ^ (N - d)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht ht0Impl
        have hSubtypeDistinct_3 : (t : ℂ) ≠ 0 := ht0Impl
        have hnt : 0 < ‖t‖ ^ d := pow_pos (norm_pos_iff.mpr hSubtypeDistinct_3) d
        have heq : h b t * ∑ a, E a b t * (q a).eval t = (h b t * S t) * t ^ d := by
          simp only [hS, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [heq, norm_mul, norm_pow] at ht
        have hsplit : C * ‖t‖ ^ N = (C * ‖t‖ ^ (N - d)) * ‖t‖ ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hDLeN.le]
        rw [hsplit] at ht
        exact le_of_mul_le_mul_right ht hnt
      · have : Tendsto (fun t : ℂ => C * ‖t‖ ^ (N - d)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (N - d))) :=
          ((continuous_norm.pow _).const_mul C).tendsto 0 |>.mono_right le_rfl
        rw [norm_zero, zero_pow hpos.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have huniq := tendsto_nhds_unique hTendstoIdentity_5 hTendstoGtRange
    rw [← hS0]
    exact (mul_eq_zero.mp huniq).resolve_left (listHeightLog b)
  intro a
  ext d
  rw [key d a, Polynomial.coeff_zero]

end Arithmetic.MilnorWood.VolumePositivity.CardFinsuppAntidiagNatEqTheory
