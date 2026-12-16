import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate
import P.AbcPolynomialMethod.ExplicitFieldCounting.OneStrictBound

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
namespace ExplicitBoundsLiftCondition
open _root_.NumberField MvPolynomial Arithmetic.V.EffectiveForm

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aevalIdentity_747 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem filterIdentity_61 {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    filterInProof_3 (fun i => (e i : F)) (fun i => (v i : F)) f = ((filterInProof_3 e v f : ℚ) : F) := by
  simp only [filterInProof_3, aevalIdentity_747, Rat.cast_sum, Rat.cast_mul]

theorem filterLeAeval (w : AbsoluteValue F ℝ) {p n : ℕ}
    (hvalImpl : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (filterInProof_3 e v f) ≤ padicNorm p (aeval e f) * c) :
    w (filterInProof_3 (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [filterIdentity_61, aevalIdentity_747, hvalImpl, hvalImpl, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem filterIdentity_6 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : filterInProof_3 y u
    (X a) = u a := by
  classical
  simp [filterInProof_3, pderiv_X, Pi.single_apply]

theorem filterEqSub {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    filterInProof_3 y u (X a - X b) = u a - u b := by
  rw [← filterIdentity_6 y u a, ← filterIdentity_6 y u b]
  simp only [filterInProof_3, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem filterIdentity_38 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    filterInProof_3 y u (C 1 + X i) = u i := by
  rw [← filterIdentity_6 y u i]
  simp only [filterInProof_3, map_add, pderiv_C, zero_add]

theorem boundedDegree (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (bGt σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (bGt σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_15 (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} (i j : σ) : Bounded 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (bGt σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (boundedDegreeMvPolynomial bGt i)
      ((bGt σ σ 1 1 (X j) 0).2.2.2.2.1 (boundedDegreeMvPolynomial bGt j))

theorem boundedDegreeMvPolynomial_94 (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} (i : σ) : Bounded 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (bGt σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((bGt σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (boundedDegreeMvPolynomial bGt i)

theorem sqrtBound {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.addBound_4 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.powBoundInProof_4 h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.mulLeMax h2 h2) (by norm_num)⟩

theorem factorialDivisibility_4 (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorialDivisibility_4 B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem isIntegralMatrix {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (AbsoluteValueDualNumberTheory.matrixInProof_74 z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [AbsoluteValueDualNumberTheory.matrixInProof_74, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open _root_.NumberField MvPolynomial Arithmetic.V.EffectiveForm
    ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition

theorem bGtRadical : AbsoluteValueDualNumberTheory.ExplicitBoundsLiftCondition := by
  intro bGt maximalIdealEqLog radical powDvdIdeal strict G G' hG speed g d m F _ _ τ z R e v a torsionPoints hinj hint
      hradImpl he hvImpl hVolumeIdentity_2
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at hvImpl
  have hABound_5 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← hABound_5]
  obtain ⟨hBle, htargetInProof⟩ := sqrtBound hG g
  have frameInProof_8 : g + 2 + 2 ≤ G (g + 2) := hG.1.addBound_4 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨hPowEqMapPow, minAnalyticAt, hw, -⟩ := maximalIdealEqLog F
  apply CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.isIntegralInProof_22
  intro w
  obtain ⟨hn, hvalImpl, -, -⟩ := hw w
  obtain ⟨p, hAevalEqPow⟩ : ∃ p, hPowEqMapPow w = p := ⟨_, rfl⟩
  rw [hAevalEqPow] at hvalImpl
  have := Fact.mk p.2
  have hNle : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_23 (F := F) hvalImpl (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (powDvdIdeal _ hB0).2 F w.1 hw1
    have hValuationBound : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ minAnalyticAt w := hvalImpl
    have hΛ : ∀ f, Bounded (G (g + 2)) f →
        w.1 (filterInProof_3 (AbsoluteValueDualNumberTheory.matrixInProof_74 z) (AbsoluteValueDualNumberTheory.polynomialUniv z β) f) ≤ ((1 : ℚ) : ℝ) ^ minAnalyticAt w * w.1
            (aeval (AbsoluteValueDualNumberTheory.matrixInProof_74 z) f) := by
      intro f hf
      rw [he, hvImpl]
      have h := hVolumeIdentity_2 f (boundedDegree bGt hBle hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact filterLeAeval w.1 hValuationBound e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (boundedDegree bGt (by omega) (boundedDegreeMvPolynomial bGt a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_12 (hint a) w)
    rw [one_mul, filterIdentity_6, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (factorialDivisibility_4 (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial htargetInProof)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (hNle c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have hpmImpl : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have coprimeCard : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneStrictBound_19 (F := F) hvalImpl hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have hallImpl : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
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
    have hPowerSeriesDistinct : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => coprimeCard (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk hkN =>
      hPowerSeriesDistinct k (Nat.dvd_factorial hk hkN)
    have coefficientNormInProof : AbsoluteValueDualNumberTheory.lamInProof w'.1 (G (g + 2)) 1 := by
      have hT := (powDvdIdeal _ hB0).2 F w'.1 hw1
      rwa [hPowerSeriesDistinct _ (Nat.factorial_dvd_factorial hBle)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ minAnalyticAt w' with expInProof_162
    have hValueNonneg_23 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, Bounded (G (g + 2)) f →
        w'.1 (filterInProof_3 (AbsoluteValueDualNumberTheory.matrixInProof_74 z) (AbsoluteValueDualNumberTheory.polynomialUniv z β) f) ≤ Λ * w'.1 (aeval (AbsoluteValueDualNumberTheory.matrixInProof_74 z) f) := by
      intro f hf
      rw [he, hvImpl]
      have h := hVolumeIdentity_2 f (boundedDegree bGt hBle hf) p p.2
      refine filterLeAeval w'.1 hv' e v f (by positivity) (h.trans ?_)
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
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (boundedDegree bGt (by omega) (boundedDegreeMvPolynomial_15 bGt a₁ b₁)) coefficientNormInProof hinj hValueNonneg_23.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, filterEqSub, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := isIntegralMatrix z hint i
        rwa [he] at h
      have h := CycleTypeRingOfIntegersTheory.InfiniteMvPolynomialCondition_3.oneBound_12 hc w'
      rw [hval'] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) hn0Impl).1 h
    have hFactorialInrIdentity : ∀ i, w'.1 (AbsoluteValueDualNumberTheory.polynomialUniv z β i) ≤ 1 := by
      intro i
      rw [hvImpl]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have hviImpl : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := hVolumeIdentity_2 (X i) (boundedDegree bGt (by omega) (boundedDegreeMvPolynomial bGt i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [filterIdentity_6, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have lamInProof_79 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := hVolumeIdentity_2 (C 1 + X i)
              (boundedDegree bGt (by omega) (boundedDegreeMvPolynomial_94 bGt i)) p p.2
          have logHeightLeFinrank : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [logHeightLeFinrank, if_pos (Or.inr lamInProof_79), lamInProof_79, filterIdentity_38] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hviImpl)
    have hq1Impl : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) hn0Impl
    have hlt := strict F w'.1 d Λ z β hw1 hq1Impl (fun k hk factorialInProof_2 => hunit k hk (by omega))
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

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
