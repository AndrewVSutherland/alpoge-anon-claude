module
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModStar
public import P.SerreUniformityBounds.WeilRepresentationForms.OneLeLog

@[expose] public section

namespace Corollaries

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

open CorollariesCondition_23.valuationInProof CorollariesCondition_23.BilinMapToQuadraticMapTheory CorollariesCondition_23.UnivGcdCondition
  CorollariesCondition_23.ExpHalfOneLeFloorIffTheory in
theorem hzeroLog : CorollariesCondition_23 := by
  intro hE hW hU p n _ κ ρ J τ hp hn hκ hρ _ hneg hJImpl hτ hy hzeroImpl
  have hL := powLeLog_11 hp
  have hPowEqZeroLe := powLeP_2 hp
  have hy1 : 1 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.log p ^ 20 := one_le_pow₀ (by linarith)
    linarith
  set S := ∑ c : Fin 3 → ZMod 48, ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x) with hS
  have hpos : ∀ d : ZMod 48, 0 < arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (expLeZMod d τ hy1 hPowEqZeroLe)
  have hS0 : 0 < S := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ZMod 48, starApply κ c ≠ 0 := by
      have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
          (fun i => (((v i : ZMod 48)).val : ℤ)) = v → ∃ c : Fin 3 → ZMod 48, starApply κ c ≠ 0 := by
        intro v hvImpl hvalImpl
        refine ⟨fun i => (v i : ZMod 48), ?_⟩
        have h1 := hκ.1 v
        simp only [hvImpl, and_self, ↓reduceIte] at h1
        simp only [starApply, hvalImpl, ne_eq, Int.cast_eq_zero]
        intro h0
        rw [h0] at h1
        norm_num at h1
      rcases hn with rfl | rfl | rfl | rfl
      · exact key ![1, 47, 0] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 2, 1] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 4, 47] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![5, 45, 46] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
    have hle : ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x) ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun c : Fin 3 → ZMod 48 =>
        ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x))
        (fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hpos (c i)).le)) (a := c) (by simp only [Finset.mem_univ])
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hc) (Finset.prod_pos fun i _ => hpos (c i))) hle
  set θ := expInProof_4 (p := p) κ τ with hθ
  set N := zMod_21 J with hN
  have : Fact (2 < p) := ⟨by omega⟩
  have hLogEqBy_13 : (1 : SL(2, ZMod p)) ∈ N := by simp [hN, zMod_21]
  have hZModIdentity_20 : (-1 : SL(2, ZMod p)) ∈ N := by simp [hN, zMod_21]
  have hNeInProof : (-1 : SL(2, ZMod p)) ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
    simp at this
    exact ZMod.neg_one_ne_one this
  have hPowEqPowLePowLeft_8 : ∀ φ : (Fin 3 → ZMod p) → ℂ, zMod_13 ρ 1 φ = φ := by
    intro φ
    funext x
    simp only [zMod_13, map_one, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hxy
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  have hElim : ∀ φ : (Fin 3 → ZMod p) → ℂ, star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h0 : ∑ g ∈ N, star θ ⬝ᵥ zMod_13 ρ g θ = 0 := by
    have : star θ ⬝ᵥ zMod_28 ρ J θ = 0 := by rw [hzeroImpl]; simp
    rw [← this]
    simp only [zMod_28, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  set N' := (N.erase 1).erase (-1) with hN'
  have hsplit : ∑ g ∈ N, star θ ⬝ᵥ zMod_13 ρ g θ = star θ ⬝ᵥ zMod_13 ρ 1 θ +
      star θ ⬝ᵥ zMod_13 ρ (-1) θ + ∑ g ∈ N', star θ ⬝ᵥ zMod_13 ρ g θ := by
    rw [← Finset.add_sum_erase N _ hLogEqBy_13, ← Finset.add_sum_erase (N.erase 1) _ (Finset.mem_erase.2 ⟨hNeInProof, hZModIdentity_20⟩)]
    ring
  set Θ := ∑ x, ‖θ x‖ ^ 2 with hΘ
  have hStarEqBy : 2 * Θ ≤ ∑ g ∈ N', ‖star θ ⬝ᵥ zMod_13 ρ g θ‖ := by
    rw [hPowEqPowLePowLeft_8, hneg, hElim, h0] at hsplit
    have heq : (((2 * Θ : ℝ)) : ℂ) = -∑ g ∈ N', star θ ⬝ᵥ zMod_13 ρ g θ := by
      rw [hΘ]
      push_cast at hsplit ⊢
      linear_combination (-1 : ℂ) * hsplit
    have := congrArg norm heq
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg _))] at this
    rw [this]
    exact norm_sum_le _ _
  have hsub : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], N'.filter P ⊆ N := by
    intro P _ g hg
    simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
    exact hg.1.2.2
  have hCardIdentity_6 : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], ((N'.filter P).card : ℝ) ≤ 4 * p := by
    intro P _
    exact_mod_cast (Finset.card_le_card (hsub P)).trans (zModLePow_8 hJImpl)
  have hFilterIdentity_3 : ((N'.filter fun g : SL(2, ZMod p) => g 1 0 = 0).card : ℝ) ≤ 4 * p := hCardIdentity_6 _
  have hExpNonneg : 0 ≤ 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := mul_nonneg (by positivity) hS0.le
  have hA : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), ‖star θ ⬝ᵥ zMod_13 ρ g θ‖ ≤
      4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) := by
    calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) *
          (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := by
          refine Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
          exact zModGt_53 hκ hn hρ hJImpl τ hy1 hPowEqZeroLe hg.1.2.2 hg.2 hg.1.2.1 hg.1.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hFilterIdentity_3 hExpNonneg
  have hB : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), ‖star θ ⬝ᵥ zMod_13 ρ g θ‖ ≤
      48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), zModStar ρ τ g ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have := zModGt_63 hκ ρ τ hy1 hPowEqZeroLe g
    linarith
  set X := 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) with hX
  have hrX : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), zModStar ρ τ g ≤ √X := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    exact (le_abs_self _).trans (Real.abs_le_sqrt (powBoundInProof_829 hU hp hρ hτ hg.2))
  have hr0 : ∀ g, 0 ≤ zModStar ρ τ g := fun g => Real.sqrt_nonneg _
  have toIntegerInProof : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0),
      zModStar ρ τ g ^ 3 ≤ zModStar ρ τ g ^ 2 * √X := by
    intro g hg
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hrX g hg) (sq_nonneg _)
  have hε : 48 ^ 3 * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), zModStar ρ τ g ^ 3 ≤ 1 / 10 := by
    by_cases hcaseImpl : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · obtain ⟨hA1, hAB, frameInProof_8, hPowEqPowLePowRight_87, finsuppSingle_53⟩ := oneLeLog_24 hp hy hcaseImpl
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) finsuppSingle_53
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), zModStar ρ τ g ^ 2 * √X :=
            Finset.sum_le_sum toIntegerInProof
        _ ≤ ∑ g ∈ N, zModStar ρ τ g ^ 2 * √X := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
            exact hsub _
        _ = (∑ g ∈ N, zModStar ρ τ g ^ 2) * √X := by rw [Finset.sum_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            calc _ ≤ ∑ g ∈ N, 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
                  ((elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) :=
                  Finset.sum_le_sum fun g _ => powLeLog_22 hW hU hp hρ hτ hcaseImpl g
              _ = 48 ^ 2 * ((N.card * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) +
                  ((∑ g ∈ N, ((elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card : ℕ) : ℝ)) / p) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                  push_cast
                  ring
              _ ≤ _ := by
                  have hc := zModLePow_8 hJImpl
                  have prodMulDistribHprod := zModLeLog hE hJImpl _ _ hA1 hAB frameInProof_8 hPowEqPowLePowRight_87
                  have cardInProof_126 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast hc
                  gcongr
    · push Not at hcaseImpl
      have hh := powBoundInProof_699 hp hcaseImpl
      rw [← hX] at hh
      refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * p * X * √X) (by norm_num)) (le_of_eq_of_le (by ring) hh)
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), X * √X := by
            refine Finset.sum_le_sum fun g hg => (toIntegerInProof g hg).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            simp only [Finset.mem_filter] at hg
            exact powBoundInProof_829 hU hp hρ hτ hg.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * p * (X * √X) := mul_le_mul_of_nonneg_right (hCardIdentity_6 _) (mul_nonneg (by rw [hX]; positivity) (Real.sqrt_nonneg _))
        _ = 4 * p * X * √X := by ring
  have hPowIdentity_9 := expBound_96 hp hy1
  have hlowImpl := expBound_153 hp hy
  have intermediateFieldAdjoin_53 := zModLeSum_2 hκ τ hy1 hPowEqZeroLe
  have hsum := Finset.sum_filter_add_sum_filter_not N' (fun g : SL(2, ZMod p) => g 1 0 = 0)
    (fun g => ‖star θ ⬝ᵥ zMod_13 ρ g θ‖)
  have e1 : 4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hlowImpl hS0.le
    linarith
  have e2 : 48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), zModStar ρ τ g ^ 3 ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hε hS0.le
    linarith
  have e3Impl : (1 - 1 / 10) * S ≤ Θ := by
    refine le_trans ?_ intermediateFieldAdjoin_53
    exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
  linarith

end Corollaries
