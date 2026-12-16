import P.BombieriLangHeights.HeightTransferSites.LiftCondition
import P.BombieriLangHeights.HeightTransferSites.BGtFinrank
import P.BombieriLangHeights.HeightTransferSites.FactorialBoundLogPos

namespace Arithmetic.Brody

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer

def ContainsSpecialLinearImpl (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → Site M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M), g ≤ s → Data s B e ![] →
    X.CardNatAbsCondition s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.ComputableNumberFieldCondition B a 0 X.x

theorem cRkRange {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → Site M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (existsCountable : MvPolynomialCondition_7) (mvPolynomialLeFinrank : MvPolynomialDataCondition_9 G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M), g ≤ s →
      Data s B e ![] → X.CardNatAbsCondition s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, IsClosedIsOpenCondition X B v) :
    ContainsSpecialLinearImpl G' Q := by
  intro g s M r B e X valuationLtIsAlgebraic hd hX ne pos hQ
  obtain ⟨v, hvImpl, hm⟩ := many g s M r B e X valuationLtIsAlgebraic hd hX ne pos hQ
  refine ⟨_, ?_, existsCountable M r _ v B X hm (mvPolynomialLeFinrank s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.dimBound
  have two : s + 2 ≤ G^[1] s := hG.addBound_4 s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.add_memInProof two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.mulLeMax (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.derivIdealSheafIterate_pow_le (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.mulLeMax (hG.mulLeMax (hG.up a (by norm_num)) hvImpl) (hG.up b (by norm_num))
  have d := hG.add_memInProof c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.mulLeMax (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.derivIdealSheafIterate_pow_le (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem finrankFree {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → Site M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : ValuationCondition G) (hL : Lift G₁ G') (bGt : SizeCalculus.ModelCondition G) (algebraicIndependentGtIdeal : HeightTransfer.PrimeCharPCondition G G₁) (impArithmeticGt : MvPolynomialDataCondition_13 G)
    (factorialBound : ContainsSpecialLinearImpl G Q) : MvPolynomialDataCondition_16 G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := algebraicIndependentGtIdeal (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.addBound_4 _
    exact b.trans (hL.le (h₁.powBoundInProof_4 (le_trans (by omega) (h₁.add_memInProof two two))) (by norm_num))
  have hc := countNonneg (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have valuationLtIsAlgebraic : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.addBound_4 s
  obtain ⟨m, hm, effectiveForm_2⟩ : ∃ m ≤ G s, X.ComputableNumberFieldCondition B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.topIdentity_11 n₀ O hO.1) hO.2.1⟩
    refine factorialBound g s M r B e X valuationLtIsAlgebraic ⟨by omega, fun j => ⟨(hd.2.1 j).1, boundedDegree valuationLtIsAlgebraic (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := bGt.2.2.2.2.2.2.2.2.1 X.indepInProof_4 s _ X.x X.T ρ rfl hX (boundedDegree valuationLtIsAlgebraic hρ) h
    exact free ⟨H, H₀, boundedDegree (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.powBoundInProof_4 (hG.add_memInProof (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (impArithmeticGt (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, boundedDegree (by omega) (hd.2.1 j).2⟩, fun i => boundedDegree (by omega) (boundedDegreeMvPolynomial i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using effectiveForm_2.powNeZero_10) F y sp).resolve_left
    fun h => free (exceptionalInProof (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.add_memInProof hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.addBound_4 _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have mulMemOfReal : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right mulMemOfReal hc, mul_le_mul_of_nonneg_right mulMemOfReal hh]

end Arithmetic.Brody
