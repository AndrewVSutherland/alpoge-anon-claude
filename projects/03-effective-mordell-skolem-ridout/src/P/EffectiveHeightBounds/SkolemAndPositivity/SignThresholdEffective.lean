import P.EffectiveHeightBounds.SkolemAndPositivity.DominantIndicesEqZero
import P.EffectiveHeightBounds.LinearRecurrences.UnivStrictBound
import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth4
import P.EffectiveHeightBounds.FormHeights.AlgebraMap4

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem signThresholdWithGt {A : ℕ → ℕ → ℕ → ℕ → ℕ} {naturalInProof_98 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : ComputableCondition_9 A) (hC : ComputableCondition_8 naturalInProof_98)
    (atNatCast : IsRecurrenceSkolemPeriodCondition) (argumentInProof_81 : IsRecurrenceNumberFieldCondition B) :
    SignThresholdWith fun k H => rangeSupFactorial A naturalInProof_98 k (B k H) := by
  intro k H a u hu r hr s β Q hform hs m hm
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, τ, hFinrankLeFactorial, hστ, hAevalIdentity_7⟩ := argumentInProof_81 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, realInProof_99, logHeightInProof_8, hCoeffIdentity_5⟩ := hAevalIdentity_7 r hr
  obtain ⟨hcountImpl, hnr, hconj⟩ := atNatCast k H a u hu r hr s' _ _ hCoeffIdentity_5
  rw [dominantPartIdentity hform hCoeffIdentity_5]
  have hAlgEquivIdentity : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := existsUnivImage natDegreeLeRfl hform hCoeffIdentity_5 ⟨0, hs⟩
    exact Fin.pos j
  have hMinpolyIdentity_8 : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hAlgEquivIdentity), Polynomial.natDegree_map]
  have hNatDegreeEqHcount : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [hMinpolyIdentity_8] using hcountImpl
  have hdegImpl : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => hCoeffIdentity_5.2.2.1 i (by simp [h])
  have hα : ArithmeticRothCondition α := by
    refine ⟨fun i h => hCoeffIdentity_5.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have hAddIdentity_236 : ∀ i, IsIntegralCondition ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(realInProof_99 i).1, fun φ => ((realInProof_99 i).2 φ).trans (by linarith)⟩
  have hMemInsertOfMemIdentity : ∀ i j, IsIntegralCondition ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(logHeightInProof_8 i j).1, fun φ => ((logHeightInProof_8 i j).2 φ).trans (by linarith)⟩
  have factorialInProof_189 : ∀ i, ‖σ (α i)‖ ≤ dominantModulus fun i => σ (α i) := fun i => by
    unfold dominantModulus
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = dominantModulus fun i => σ (α i) :=
    ⟨i₀, by unfold dominantModulus; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = dominantModulus fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = dominantModulus fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    univStrictBound_2 hA hC σ τ hστ α P hnk hFinrankLeFactorial hα hP0 hdegImpl hAddIdentity_236 hMemInsertOfMemIdentity hR factorialInProof_189 m hm
  have hexpImpl : (u (skolemPeriod k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [hCoeffIdentity_5.2.2.2 m, expPolySum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ dominantIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have hRealEqTrue : (∑ i ∈ dominantIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    dominantIndicesEqZero hCoeffIdentity_5.1 hconj (m : ℝ) m
  rw [hS] at hRealEqTrue
  have hV : dominantPart (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold dominantPart
    rw [hS]
  have hu' : (u (skolemPeriod k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re hexpImpl
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hAlgEquivIdentity)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [hRealEqTrue])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem signThresholdEffective (atNatCast : IsRecurrenceSkolemPeriodCondition)
    (argumentInProof_81 : ComputableCondition_46) : SignThresholdEffective := by
  obtain ⟨A, hasCompactSupportInProof_5, hA⟩ := algebraMapUnivFilter
  obtain ⟨naturalInProof_98, hCc, hC⟩ := primrecNatMul_2
  obtain ⟨B, hBc, hB⟩ := argumentInProof_81
  exact ⟨fun k H =>
      rangeSupFactorial (fun n e d t => A (n, e, d, t)) (fun N d => naturalInProof_98 (N, d)) k (B k H),
    computableGt_101 hasCompactSupportInProof_5 hCc hBc, signThresholdWithGt hA hC atNatCast hB⟩

end Arithmetic.Roth.Positivity
