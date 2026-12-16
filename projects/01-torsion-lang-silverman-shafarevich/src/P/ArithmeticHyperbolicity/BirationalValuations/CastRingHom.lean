import P.ArithmeticHyperbolicity.BirationalValuations.ValNegMapRatCast
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlaceLeFinrank

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang.HwxValNegTheory

open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

section GeneralTypeModels

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem aevalIdentity_763 {M : ℕ} (s : PointImpl K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, hvImpl⟩ := aevalIdentity_209 s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [mvPolynomialIdentity_17 s hm (pow_mem (hx b).1 n) hinv, valuationEqUnder s (hx b).1, hvImpl, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem aMembership_33 {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have honeImpl : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have hprodImpl : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [honeImpl] at hprodImpl
  exact lt_irrefl _ hprodImpl

variable [NumberField E]

theorem castRingHomInProof_2 (mvPolynomialIffValuation : PointAbsoluteValueCondition) {Y : Model k K} (Δ : ModelCountSizeEqnData Y) (s : PointImpl K F) {π : PointImpl F E}
    (hπ : ArithmeticCondition_4 π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (levelInProof_20 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.ValuationSubringValuationCondition_4 T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.IsSmoothIsSaturatedCondition (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := mvPolynomialIffValuation F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => aMembership_33 hπ w.1 O hO ha
  have hCircleMapDistinct : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have hwO : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have hlt1 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have hTranscendentalDistinct_3 : s.val (Y.x b) ≠ 0 := valuationNeZero s hxb.1 (levelInProof_20 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 hTranscendentalDistinct_3
  have infinitePlaceInProof_41 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, hValuationEqBy_2⟩ := hx i
    have hvalImpl : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [mvPolynomialIdentity_17 s (hy i).1 hxb.1 (levelInProof_20 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [hvalImpl]
    exact hCircleMapDistinct _ (iffIff_2.1 hm).2 (by rwa [pointEqIffIffEq] at hValuationEqBy_2)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    aevalIdentity_763 s hk Y.x y hy hy0 (levelInProof_20 b) (Δ.homogeneous j l')
  obtain ⟨uniformPoints, hUniformPointsIffIff⟩ := iffIff_2.1 he
  rw [pointEqIffIffEq] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ hUniformPointsIffIff).2.2 hlt
  have finsuppSingle_53 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, hr2Impl⟩ := iffIff_2.1 hrm
    have hIsIntegralEqPolynomial := hCircleMapDistinct _ hr2Impl (by rwa [pointEqIffIffEq] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, algebraMapInProof_2 s hr1 uniformPoints, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hIsIntegralEqPolynomial)).trans_lt hvu
  rcases hc O (fun c hcTImpl => hCircleMapDistinct c (hT c hcTImpl) (hw c hcTImpl)) j b hyb infinitePlaceInProof_41 with ⟨l', hl'⟩ | ⟨x', hEvalIffIdentity, hHe_2⟩
  · exact absurd hl' (not_le.2 (finsuppSingle_53 l'))
  have hNormLeMul := hHe_2 l
  rw [(hE l).2] at hNormLeMul
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with hudef
  have hlev := Δ.valuePos_15
  have hValuationEqPowLtOne : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le hEvalIffIdentity hlev.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | hPosIffNeZeroIdentity
  · rw [hw0, pow_zero] at hNormLeMul
    exact absurd hNormLeMul (not_le.2 hValuationEqPowLtOne)
  have hOMembership_7 : x' ∈ O := (O.valuation_le_one_iff x').1 hEvalIffIdentity.le
  have hLevel_3 := hsub x' hOMembership_7
  have hwx' := idealBound_7 w (hlt1 x' hEvalIffIdentity)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have hv0Impl : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow hlev.ne'] at hNormLeMul
        exact (pow_eq_zero_iff hPosIffNeZeroIdentity.ne').1 (le_antisymm hNormLeMul zero_le)
      rw [(Valuation.zero_iff _).1 hv0Impl, valueEqZero_112, map_zero, zero_pow hPosIffNeZeroIdentity.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have hCoeffEqAlgebraMap_2 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have hPolynomialIdentity_4 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ hNormLeMul zero_le
    have hq := hsub _ hPolynomialIdentity_4
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [valuationEqUnder π hUniformPointsIffIff, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) hCoeffEqAlgebraMap_2]
          rw [algebraMapInProof_2 π hq (pow_mem hLevel_3 _), valuationEqUnder π hLevel_3, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (hwO _ hPolynomialIdentity_4) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (idealStrictBound w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end GeneralTypeModels

end Arithmetic.BombieriLang.HwxValNegTheory
