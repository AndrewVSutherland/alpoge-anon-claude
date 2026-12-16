import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.OneStrictBound
import P.AbcPolynomialMethod.ExplicitFieldCounting.BGtRadical

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds_9
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory

theorem finsuppIdentity_7 {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem singleEqOrNe {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : LamNatAbsCondition B 1 ξ)
    (a : Fin d) :
    LogConditionCondition_2 B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [finsuppIdentity_7] at hd

theorem singleSubApply {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : LamNatAbsCondition B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : LogConditionCondition_2 B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, finsuppIdentity_7] at hd
  exact hd

theorem padicNormLeOne_5 {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have hvImpl : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds_9

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory _root_.NumberField MvPolynomial Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
  CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds_9

theorem radicalStrict : ExplicitBoundsCountingFieldsBounds_9 := by
  intro maximalIdealEqLog radical powDvdIdeal strict B d m F Φ _ _ τ z R e v a ξ hdB hDL hinj hint hradImpl he hvImpl hVolumeIdentity_2
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at hvImpl
  have hABound_5 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← hABound_5]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos hdB
  have htargetInProof : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨hPowEqMapPow, minAnalyticAt, hw, -⟩ := maximalIdealEqLog F
  apply CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.isIntegralInProof_22
  intro w
  obtain ⟨hn, hvalImpl, -, -⟩ := hw w
  obtain ⟨p, hAevalEqPow⟩ : ∃ p, hPowEqMapPow w = p := ⟨_, rfl⟩
  rw [hAevalEqPow] at hvalImpl
  have := Fact.mk p.2
  have hNle : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_23 (F := F) hvalImpl
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (powDvdIdeal B hB0).2 F w.1 hw1
    have hValuationBound : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ minAnalyticAt w := hvalImpl
    have hΛ : ∀ i, w.1 (filterInProof_3 (matrixInProof_74 z) (polynomialUniv z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ minAnalyticAt w * w.1 (aeval (matrixInProof_74 z) (ξ i)) := by
      intro i
      rw [he, hvImpl]
      have h := hVolumeIdentity_2 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.filterLeAeval w.1 hValuationBound e v (ξ i) zero_le_one h
    have hs := ExplicitBoundsCountingFieldsBounds_9.singleEqOrNe hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_12 (hint a) w)
    rw [one_mul, CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.filterIdentity_6, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.factorialDivisibility_4 B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (hNle c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have hpmImpl : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have coprimeCard : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneStrictBound_19 (F := F) hvalImpl hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have hallImpl : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← hABound_5]
    obtain ⟨hn', hval', -, -⟩ := hw w'
    have hq' : hPowEqMapPow w' = p := by
      by_contra hNeInProof
      have := Fact.mk (hPowEqMapPow w').2
      have h1 := hval' ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => hNeInProof (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at hval'
    have hn0Impl : minAnalyticAt w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ minAnalyticAt w' := hval'
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have hPowerSeriesDistinct : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => coprimeCard (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk hkN =>
      hPowerSeriesDistinct k (Nat.dvd_factorial hk hkN)
    have coefficientNormInProof : lamInProof w'.1 B 1 := by
      have hT := (powDvdIdeal B hB0).2 F w'.1 hw1
      rwa [hPowerSeriesDistinct _ (Nat.factorial_dvd_factorial htargetInProof)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ minAnalyticAt w' with expInProof_162
    have hValueNonneg_23 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (filterInProof_3 (matrixInProof_74 z) (polynomialUniv z β) (ξ i)) ≤
        Λ * w'.1 (aeval (matrixInProof_74 z) (ξ i)) := by
      intro i
      rw [he, hvImpl]
      have h := hVolumeIdentity_2 i p p.2
      refine CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.filterLeAeval w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := ExplicitBoundsCountingFieldsBounds_9.singleSubApply hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ coefficientNormInProof hinj
          hValueNonneg_23.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.filterEqSub, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.isIntegralMatrix z hint i
        rwa [he] at h
      have h := CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_12 hc w'
      rw [hval'] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) hn0Impl).1 h
    have hFactorialInrIdentity : ∀ i, w'.1 (polynomialUniv z β i) ≤ 1 := by
      intro i
      rw [hvImpl]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have hviImpl : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := hVolumeIdentity_2 j p p.2
        rw [hj, CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition.filterIdentity_6, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (ExplicitBoundsCountingFieldsBounds_9.padicNormLeOne_5 (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hviImpl)
    have hq1Impl : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) hn0Impl
    have hlt := strict F w'.1 d Λ z β hw1 hq1Impl
        (fun k hk factorialInProof_2 => hunit k hk ((factorialInProof_2.trans hdB).trans htargetInProof))
      (fun b => CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_12 (hint b) w') hFactorialInrIdentity hdiff a
    have hPadicNorm : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := hval' ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [expInProof_162]
      simpa using h
    rw [map_mul, hPadicNorm]
    exact (inv_mul_lt_iff₀ hValueNonneg_23).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R hradImpl p.2 hpmImpl hallImpl w hwp
  rw [← hABound_5] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (hNle _)).trans hle

end ExplicitBounds.CountingFieldsBounds.TowerConstants
