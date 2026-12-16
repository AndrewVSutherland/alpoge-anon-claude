import P.ArithmeticHyperbolicity.PluriformHeightBounds.Point

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField
open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory Arithmetic.BombieriLang.HwxValNegTheory

namespace Arithmetic.GeneralTypeModels

theorem powBoundFilterCondition : SubmoduleNumberFieldCondition := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ hdefImpl hT
  obtain ⟨hptImpl, a, ha, hGt_52⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [ModelCountSizeEqnData.countSize] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := BombieriLang.idealImageSubsetNonunitsValuation F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => aMembership_33 hπ w.1 O hO ha
  have hCircleMapDistinct : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have hwO : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have hlt1 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.lamNeZero hptImpl.1 b fun i => (iffIff_2.1 (hx i).1).1
  have infinitePlaceInProof_41 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, hValuationEqBy_2⟩ := hx i
    rw [← (hc.mvPolynomialIsHomogeneousXMem i b hyb).2]
    exact hCircleMapDistinct _ (iffIff_2.1 hm).2 (by rwa [pointEqIffIffEq] at hValuationEqBy_2)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.aevalEqPow_3 (Δ.homogeneous j l') b hyb (hdefImpl j l') (ha j l')
  obtain ⟨uniformPoints, hUniformPointsIffIff⟩ := iffIff_2.1 he
  rw [pointEqIffIffEq] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ hUniformPointsIffIff).2.2 hlt
  have finsuppSingle_53 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, hr2Impl⟩ := iffIff_2.1 hrm
    have hIsIntegralEqPolynomial := hCircleMapDistinct _ hr2Impl (by rwa [pointEqIffIffEq] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, algebraMapInProof_2 s hr1 uniformPoints, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hIsIntegralEqPolynomial)).trans_lt hvu
  rcases hGt_52 O (fun c hcTImpl => hCircleMapDistinct c (hT c hcTImpl).1 (hT c hcTImpl).2) j b hyb infinitePlaceInProof_41 with
    ⟨l', hl'⟩ | ⟨x', hEvalIffIdentity, hHe_2⟩
  · exact absurd hl' (not_le.2 (finsuppSingle_53 l'))
  have hNormLeMul := hHe_2 l
  rw [← (hE l).2] at hNormLeMul
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with hudef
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

end Arithmetic.GeneralTypeModels
