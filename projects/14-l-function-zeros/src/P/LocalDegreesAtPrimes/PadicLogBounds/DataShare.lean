module

public import P.WittLinearExtension.ModuleRealization.LogLeMul

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem powBoundInProof_1368 (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem logNonneg_19 (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem logNonneg_105 (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem dataShare {C : ℝ} (hC : 920 ≤ C) : d.IsCoprimeSuppCondition C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, hIdealMembership⟩ := primesLeMvPolynomial E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((hIdealMembership v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := logNonneg_18 E.H
  have hMulIdentityIdentity_12 : E.sumR = k * R := mulIdentity_636 E hR
  have hCardLeR : (E.sumR : ℝ) = k * R := by exact_mod_cast hMulIdentityIdentity_12
  have hpe := logLogNonneg_2 d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := suppLogLeDegSupp d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ≤ E.sumR := IsCoprimePadicValIntTheory.rBound_2 (IsCoprimePadicValIntTheory.onePointInfty E hp)
  have hzcImpl : ∀ v, radius (E.z v).shiftByNegFirstMoment ≤ R := fun v => by
    have := IsCoprimePadicValIntTheory.rBound_2 (E.int v); rwa [hR v] at this
  have hnn : ∀ v, radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ≤ R * (k * R) := fun v => by
    rw [← hCardLeR]; exact mul_le_mul (hzcImpl v) hfc dist_nonneg (Nat.cast_nonneg _)
  have hSphereMembership : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
        A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (hIdealMembership v).2.2 (E.ringHomBound (atTopElim p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := logLeMul_2 hC k R E.H (fun h => by rw [← hMulIdentityIdentity_12] at h; exact RedDisjointEmptyLeftTheory.oneBound_4 E h)
  have coefficientNormInProof := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (logNonneg_19 k R)
  have hT2Impl := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (logNonneg_105 E.H k R)
  rw [hCardLeR] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := sumBound_21 E hp hR (ht p) (ln := fun v => padicValIntLog (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (hIdealMembership v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR] at mid
    linarith [hpe.1]
  · have hu := IsCoprimePadicValIntTheory.valueNeZero_23 E hp v
    have h1 := ArithmeticGaussianGeometry.mvPolynomialLog hu (E.ringHomBound (atTopElim p)) (E.z v)
    have h2 := logBound_80 E hc hp v
    have hn0Impl : 0 ≤ radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 hn0Impl
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have h6Impl : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (powBoundInProof_1368 k) (by positivity)
    have h7 := le_abs_self (A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v))
    have coefficientNormMvPolynomial : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [SupportMonomialDataMatrixDegData.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ IsCoprimePadicValIntTheory.valueNeZero_23 E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have hFinrankIdentity : ht p = Real.log |(p.2 : ℝ)| := IsCoprimePadicValIntTheory.logIdentity_15 hlt
    have hOneLeLog : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := sumBound_21 E hp hR (ht  p)
      (ln := fun v => padicValIntLog (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (hIdealMembership v).2.1
        by_cases hvImpl : v = v₀
        · subst hvImpl
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have h1Impl : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, hvImpl, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) *
        (padicValIntLog (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * padicValIntLog (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).firstMoment) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hCardLeR] at mid
    have hMid_4 := hpe.2 v₀ hv₀ hlt
    have hb : d.logBound_16 (E.ringHomBound (atTopElim p)) (E.z v₀) E.sumR (E.R v₀) (p.2 / p.1) =
        d.logBound_16 (E.ringHomBound (atTopElim p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [hMulIdentityIdentity_12, hR v₀]
    rw [hb] at hMid_4
    rw [Finset.sum_filter]
    linarith

end ZeroFreeHalfPlane.ModelCondition
