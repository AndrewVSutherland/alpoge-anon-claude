import P.MumfordTateHeights.ThetaValueBounds.DivNatReplicateRow
import P.SiegelSubdomainBounds.MumfordTateBounds.PowBoundCardMembership
import P.MumfordTateHeights.ThetaValueBounds.ScLinearOrderedCommGroupWithZero
import P.MumfordTateHeights.ThetaValueBounds.BetaTriMem
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem cardMembershipSubmoduleMatrix_2 (lamIdentity : SiegelOptimalBounds.ContainsSpecialLinearCardCondition_20) : ThetaFunctions.ContainsSpecialLinearCardCondition_23 :=
  have h := cardMembership
  have c2 := h.submoduleMatrix_60 h.hA1
  ThetaFunctions.lamIdentity_30 h.hC0Impl ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq cardMatrixCardMembership lamIdentity (h.hE2Impl h.frameInProof_25 h.hR1) (ThetaFunctions.addIdentityCard (ThetaFunctions.submoduleMatrix_102 h.hA1 (h.submoduleMatrix_8 h.hA1 (h.hA3 h.hA2)
    (h.hMap_12 h.hB1 h.hB2 h.frameInProof_3 h.frameInProof_8) h.hcomapImpl c2 (h.hMap_19 h.hC0Impl c2) h.frameInProof_28) (h.submoduleMatrix_21 h.hA1 (h.hMap_10 h.frameInProof_4)) (h.submoduleMatrix_28 h.hA1)) h.frameInProof_25)
    (ThetaFunctions.cardRepeatAddIdentity h.frameInProof_25 h.hR1)
theorem addBoundFrameSubmonoid (f : Frame) (lamIdentity : SiegelOptimalBounds.ContainsSpecialLinearCardCondition_20) : ValuationConditionPolynomial_4 := by
  intro g M R₀ G
  have addBound_3 := f.frameInProof_10
  have dimInProof_2 := f.frameInProof_19
  have jSquaredOneApply := frameSubmonoid f
  have d0 := ThetaFunctions.finrankStrictBound
  have d3 := ThetaFunctions.D.mulIdentityCardGtLe
  have g2 := univIdentity_2 f.hL1Impl f.frameInProof_31 ThetaFunctions.pairIdentity
  have continuousLinearMapInProof := continuousLinearMapInProof dimInProof_2 f.frameInProof_35 jSquaredOneApply
  have impLieMem := fullCondition_7 f
  obtain ⟨hB₀, β⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hWithReducible_13, B, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  have hM := G.maxIdentity.1
  have g1 := existsIsPrimitiveRootPowEqOneIffDvd f.frameInProof_37 jSquaredOneApply (ThetaFunctions.MvPolynomialSubgroupCondition_7 ThetaFunctions.submoduleMatrix_30) hM G.maxIdentity.2.1 B G.overSpec
  have decayLog := cardMembershipHcomap g M R₀ G
  rw [← polynomialEqMvPolynomial] at decayLog ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.maxIdentity.2.1
  obtain ⟨κ, hAevalEqDFunLike, liftExistsNatGe⟩ := leRfl_6 addBound_3 (cBoundImp f.hL1Impl addBound_3) g c c0 R₀ hB₀ β hWithReducible_13
  obtain ⟨a, hCardEqPolynomialIdentity, e5⟩ := cardMembershipSubmoduleMatrix_2 lamIdentity (idealMvPowerSeries_2 g) _ (hB₀.E 1) (SiegelOptimalBounds.cardBound_14 hB₀ β)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  obtain ⟨c', hCardEqPolynomialIdentity_2, c1, s4Impl⟩ := cardFactorial_3 g c c0 R₀ hB₀ β hWithReducible_13
  obtain ⟨C, eCImpl⟩ : ∃ C : ℝ, C = SiegelOptimalBounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, hFinrankEqBy_7, hn⟩ : ∃ n : ℕ, n ≤ SiegelOptimalBounds.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨SiegelOptimalBounds.E 4 R₀ + SiegelOptimalBounds.E 2 R₀,
    SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hB₀ ((SiegelOptimalBounds.Le.subInProof_2 le_rfl).add (SiegelOptimalBounds.Le.primrecGtUnpair_3 le_rfl (by decide))), by
      rw [eCImpl, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl hCardEqPolynomialIdentity_2⟩
  rw [← eCImpl] at decayLog
  obtain ⟨e, hLeRflIdentity_8, he⟩ := MulIdentityMvPolynomialCondition.isNonarchimedeanIff (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact OptimalSubvarieties.MulIdentityMvPolynomialCondition.idImpl | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.const | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.add | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.mul | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.pow) | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))
  refine ⟨2 * e, (SiegelOptimalBounds.polynomialIdentity_2 (k := 14) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), ?_⟩
  clear β hWithReducible_13 hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8 hB₀ eCImpl polynomialEqMvPolynomial G
  intro τ k η hr hk hh
  have hJImpl := decayLog τ k η hr hk hh
  obtain ⟨hValuePos_3, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (impLieMem g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (addBound_3 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (jSquaredOneApply g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := powEqI m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.1 g (hasDerivAtGtEval g τ hk.1)) hI hValuePos_3 (fun c => by
    have : (s • MumfordTateBounds.intermediateFieldInProof_9 τ) (ThetaFunctions.mulMemOfReal c) = s * spanBound (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [spanBound, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [ThetaFunctions.mulMemOfReal]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have hslInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := e5 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (jSquaredOneApply g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hJImpl i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((dimInProof_2 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-ofRealIdentity τ) _ _ t0).2.2 _ _ ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.2 _ _ fun σ hσ N inlInr_2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have natDegreeBound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (continuousLinearMapInProof g σ τ u N mk inlInr_2).1, fun ψ h i j => natDegreeBound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((continuousLinearMapInProof g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => natDegreeBound.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (powBoundInProof_68 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have minInProof := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he minInProof
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have b1Impl : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have b2Impl := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (idealMvPowerSeries_2 g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2 by linarith) a
  have b3Impl := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans b2Impl) 2) κ
  replace hJImpl := fun i j => (hJImpl i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans b1Impl)
  have b4Impl : relBoundArithmeticAction τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |ofRealIdentity τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((s4Impl τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (hJImpl (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have p3Impl : 0 ≤ (x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a := by positivity
  have primrecGtPair : 0 ≤ ((x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [hJImpl i j], by linarith, sizeInProof_2 S (by linarith), 𝔩, hl,
    sizeInProof_2 ((liftExistsNatGe 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem addGtImp (a4Impl : CoreConditionRingEquivCondition) (l2Impl : TendstoFilterCondition) (d : StdIntermediateFieldCondition) {g M : ℕ} (valuationLtOne : EffectiveLieBounds.TwoFamGenSymData g M) : ∀ (τ : Pt g) k σ, subalgebraInProof M k τ →
    subgroupRingAut k σ → ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ CoreCondition (2 * M) (u (2 * M)) 1 := by
  have c2 := ThetaFunctions.MvPolynomialSubgroupCondition_7 ThetaFunctions.submoduleMatrix_30
  obtain ⟨_, 𝒯, ⟨hM, modelInProof, -⟩, -, B, -, a1⟩ := valuationLtOne
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aMemAlgebraicClosure hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), powIdentity_37] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelModularVarieties.CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, padicAlgCl_21, h⟩ := mk.val
  replace h : ∀ c, σ (spanBound M τ c) = κ * spanBound M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [depEqAlgHom] at p
    rw [spanBoundEqFinrankIdentity d hk.1, spanBoundEqFinrankIdentity d mk.tgt, ← finrankIdentityIdentity_9 d hk.1, h M _ (by positivity) dvd_rfl, finrankIdentityIdentity_9 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaFunctions.polynomialIdentity, ThetaFunctions.polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 powerSeries c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * spanBound M τ c₀ / σ (spanBound M τ c₀), div_ne_zero (mul_ne_zero padicAlgCl_21 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [matrixIdentity_3, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hImpIdentity := (B.idealIdentity_2 γ hγ).imp (coreCondition (modelInProof.mul_left 2)) (coreCondition (modelInProof.mul_left 2))
  have mulLePow : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (coreConditionIff.1 (mk.zModIdentity _ _ (by positivity) mulLePow)).trans (coreConditionIff.1 (coreCondition mulLePow u1))
  have mk' := (a4Impl g).1 σ _ _ _ _ _ _ mk ((a4Impl g).2 γ τ' mk.tgt hImpIdentity)
  obtain h | h := B.idealIdentity_2 γ hγ
  · exact ⟨_, mk', by simpa only [coreConditionIff, map_mul, u4, map_one, mul_one] using h⟩
  · have := (a4Impl g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(l2Impl g).1 (-1), show derivationInProof (-1 : matrixSymplecticGroup g ℤ) = -1 from (ThetaFunctions.matrixMapNegEq_2 1).trans (congrArg _ ThetaFunctions.matrixEqOne_5),
      ((l2Impl g).2.2.1 _).2] at this
    exact ⟨_, (a4Impl g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [coreConditionIff, map_mul, u4, map_one, mul_one, coreConditionIff.1 h, map_neg, neg_mul_neg]⟩
end OptimalSubvarieties.ThetaValueBounds
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem extInProof_107 : Ext → ContainsSpecialLinearSubmonoid := by
  intro ⟨f, _, _, matrixIdentity_5, _, b, overSpec⟩ g M valuationLtOne relativeInequalityAtValuation R₀ hB₀ β β'
  have d := frameSubmonoid f
  have g1 := addGtImp f.frameInProof_37 f.hL2 d valuationLtOne
  have g2 := addGtImp f.frameInProof_37 f.hL2 d relativeInequalityAtValuation
  obtain ⟨_, _, ⟨hM, modelInProof, -⟩, -, -, -, -⟩ := valuationLtOne
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := relativeInequalityAtValuation
  obtain ⟨C, hAevalEqDFunLike, univPiFinset⟩ := T.univPiFinset_2 f.hL2 d (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hAevalEqDFunLike
  refine ⟨8 * (M ^ 2) ^ 2 * C, (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun τ k hk => ?_⟩
  clear β β' hAevalEqDFunLike hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finiteDimensionalLeFinrank_3 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := univPiFinset τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (castToBlocks · τ) ThetaFunctions.matrixEqOne_5).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le hvImpl σ hσ N inlInr_2 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (matrixIdentity_5.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, e3Impl, e4, -⟩ := overSpec.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N inlInr_2 n => subringIdentity_26 b.2.1 mk (N := N) inlInr_2 n
  simp only [e1, e2, e3Impl, e4] at H
  obtain ⟨hcoordEach, NumberFieldLamCondition, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ modelInProof) τ hk.1
  have : ∀ j, ∃ l : idealMvPowerSeries_2 g → ℤ, (morGt T')ᵀ j = vᵀ j + toSubmoduleInProof l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, v *ᵥ toSubmoduleInProof (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, toSubmoduleInProof, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (ringHomBound M τ (vᵀ j) a) = s * ringHomBound M τ ((morGt T')ᵀ j + toSubmoduleInProof c) a := fun a => by
      obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 u1
      rw [univIdentity_5, univIdentity_5, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, h, transcendentalResidueField ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaFunctions.polynomialIdentity, ThetaFunctions.polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (hcoordEach (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := NumberFieldLamCondition ((morGt T')ᵀ j + toSubmoduleInProof c) (vᵀ j) ⟨s * ringHomBound M τ (vᵀ j) a / σ (ringHomBound M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (hvImpl j i a)
        rw [← univIdentity_5, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [toSubmoduleInProof]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N inlInr_2 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [OptimalSubvarieties.eeImpl, ThetaFunctions.eeImpl, ofReal_div, ofReal_ofNat] using (continuousLinearMapInProof f.frameInProof_19 f.frameInProof_35 d g σ τ u₀ N mk₀ inlInr_2).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, toSubmoduleInProof, show ∀ j, morGt T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end OptimalSubvarieties.ThetaValueBounds
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity submoduleField)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem extSubmoduleField_2 : Ext → submoduleField → PolynomialMonicCondition → ThetaGaloisOrbits.ContainsSpecialLinearCardCondition_24 → OnePointCenterInvariantCondition → ContainsSpecialLinearCardCondition_26 → SubmoduleCondition_6 → ContainsSpecialLinearCardCondition_17 → ContainsSpecialLinearCardCondition_33 → ValuationConditionPolynomial_4 → ContainsSpecialLinearSubmonoid → ContainsSpecialLinearSubring → PolynomialIdentityLieCondition := by
  intro ⟨f, f3Impl, _, matrixIdentity_5, _, b, _⟩ h0 h1 n1 grpOverEqSpan detEqFromCols pt dg pderivGt mvPolynomialSubring gp c1 g M b₀ ⟨G, lo, valuationLtOne, relativeInequalityAtValuation⟩ r R₀ hPowEqPowDvdPow β'
  have hB₀ := (SiegelOptimalBounds.containsSpecialLinearLeR G).1.mono hPowEqPowDvdPow
  have hWithReducible_3 := (SiegelOptimalBounds.containsSpecialLinearLeR G).2.trans hPowEqPowDvdPow
  have hMBound_19 := G.le.1.trans hPowEqPowDvdPow
  obtain ⟨M0, modelInProof, -⟩ := G.maxIdentity
  obtain ⟨e₁, hAevalEqDFunLike, mvPolynomialSubring⟩ := mvPolynomialSubring g M b₀ G
  replace hAevalEqDFunLike := hAevalEqDFunLike.trans (SiegelOptimalBounds.stepIffWIdentityLe 15 hPowEqPowDvdPow)
  obtain ⟨C, hCardEqPolynomialIdentity, gp⟩ := gp g M valuationLtOne relativeInequalityAtValuation R₀ hB₀ hWithReducible_3 hMBound_19
  obtain ⟨C₀, C0, hEquivFunIdentity_2, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + relBoundArithmeticAction τ))) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 hPowEqPowDvdPow, lo⟩
  generalize (1 / N.polynomialIdentity g : ℝ) = c at mvPolynomialSubring lo ⊢
  obtain ⟨m, e₂, hCardEqPolynomialIdentity_2, hFinrankEqBy_7, detEqFromCols⟩ := detEqFromCols (idealMvPowerSeries_2 g) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  obtain ⟨e₃, hLeRflIdentity_8, dg⟩ := dg (idealMvPowerSeries_2 g) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8
  obtain ⟨e₄, hFinrankEqRepeat, pderivGt⟩ := pderivGt (idealMvPowerSeries_2 g) M (m * r) modelInProof M0 _ (hB₀.E 4) (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.cardLeMinpoly _ hMBound_19) (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  obtain ⟨e₅, hFinrankIdentity_49, c1⟩ := c1 g r m _ (hB₀.E 3) (SiegelOptimalBounds.cardLeMinpoly _ hWithReducible_3) (SiegelOptimalBounds.cardLeMinpoly _ β') hCardEqPolynomialIdentity_2
  obtain ⟨c₁, hLeReflIdentity, n1⟩ := n1 (idealMvPowerSeries_2 g) M modelInProof M0 _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.cardLeMinpoly _ hMBound_19)
  rw [SiegelOptimalBounds.addIdentity_3] at hFinrankEqRepeat hFinrankIdentity_49 hLeReflIdentity
  obtain ⟨A₀, hMaxLeRfl, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ SiegelOptimalBounds.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (SiegelOptimalBounds.xBound_4 2 hEquivFunIdentity_2) hLeReflIdentity⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (idealMvPowerSeries_2 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, hValuePos_27, he⟩ := MulIdentityMvPolynomialCondition.matrixAckMembership (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst hZImpl hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact OptimalSubvarieties.MulIdentityMvPolynomialCondition.idImpl | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.const | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.add | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.mul | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.pow) | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))
  refine ⟨e, hValuePos_27, fun T k X ⟨hT, hr, hvImpl, _⟩ ⟨_, fkImpl, aevalIdentity_14, rk, dX, hX⟩ => ?_⟩
  clear β' hWithReducible_3 hMBound_19 hEquivFunIdentity_2 hValuePos_27 hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8 hFinrankEqRepeat hFinrankIdentity_49 hLeReflIdentity hMaxLeRfl hB₀ valuationLtOne relativeInequalityAtValuation G hPowEqPowDvdPow
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace hZImpl := congrFun hZImpl X
  replace he := he X
  beta_reduce at hp hδ hβ hZImpl he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have prodEqMul : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ modelInProof
  have d := frameSubmonoid f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N inlInr_2 n2Impl y => univIdentity_5 N _ y ▸ (b.1 g N inlInr_2 n2Impl _ hr.1).1 y
  simp only [univIdentity_5] at co
  have z0 : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, v *ᵥ toSubmoduleInProof 0 = 0 := fun v => by simp [show toSubmoduleInProof (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have z1Impl : ∀ (v : OptimalSubvarieties.subringInProof_9 g r ℝ) j, v *ᵥ toSubmoduleInProof (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, toSubmoduleInProof, Pi.single_apply]
  have nu : spanBound M (rankLeMinpoly T) = isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T)) M 0 := funext fun a => by
    rw [spanBoundEqFinrankIdentity (frameSubmonoid f) hr.1]
    simp [isAlgClosedIsLocalRing, subringInProof_7, subringIdentity, oneIdentity_19]
  have s0 := algBound h0 h1 rk (ne M M0 prodEqMul 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeffEqConstantCoeff_2 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [inlIdentityIdentity_11] at coeffEqConstantCoeff_2
  have s1 := fun j => algBound h0 h1 rk (ne M M0 prodEqMul ((morGt T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (ThetaGaloisAction.valueNeZero _) (coeffEqConstantCoeff_2 j)
  clear co coeffEqConstantCoeff_2 b matrixIdentity_5 hT rk
  generalize rankLeMinpoly T = τ at *
  generalize morGt T = v at *
  have hk : subalgebraInProof M k τ := ⟨hr.1, fkImpl, aevalIdentity_14, fun a b => by rw [matrixIdentity_3, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨b1Impl, b2Impl, b3Impl, 𝔩, hl, b4Impl⟩ := mvPolynomialSubring τ k _ hr hk (neIffNumberField h0 f3Impl hk (nu ▸ ne M M0 prodEqMul 0) dX (nu ▸ s0.2.1.trans hX))
  clear mvPolynomialSubring
  have pPImpl : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := detEqFromCols _ _ p T'.mNePolynomial d.1 (Nat.cast_nonneg _) (sizeInProof_2 b3Impl pPImpl)
  clear detEqFromCols
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have hDivNat : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : subgroupInProof_19 (MumfordTateBounds.intermediateFieldInProof_9 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [ThetaFunctions.mulMemOfReal, finrankIdentity]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (grpOverEqSpan.2 g τ hr.1) (a1 l).1 M0 prodEqMul
  have inlInr_2 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, l2Impl, d2, r2⟩ := finiteDimensionalLeFinrank_5 k₁ (b := β) (P := fun (i : Fin (m * r)) K => SubmoduleMatrixCondition K (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (derivationInProof (matrixInProof_123 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (inlInr_2 i.divNat)
    obtain ⟨K₁, _, u1, y1Impl, w1Impl⟩ := finiteDimensionalLeFinrank_3 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := inlInr_2 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, primrecGtUnpair, w2Impl, y2⟩ := dg _ _ _ K₁ _ _ T' (inlInr_2 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, wittVector, submoduleExpSym, hRLeY⟩ := dg _ _ _ K₂ _ _ T' (inlInr_2 _) fun σ hσ => G K₂ (u1.trans primrecGtUnpair) σ hσ 0
    rw [z1Impl] at y2
    rw [z0] at hRLeY
    refine ⟨K₃, inferInstance, submoduleExpSym.trans ((Nat.mul_le_mul_right _ (w2Impl.trans (Nat.mul_le_mul_right _ w1Impl))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (wittVector (primrecGtUnpair y1Impl)) (fun a b => wittVector (y2 a b)) hRLeY a b)⟩
    have := hDivNat i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, n2Impl, -, toNNRealSubmodule⟩ := n1 _ _ _ g T' (MumfordTateBounds.hasDerivAtGtEval g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ sInfAlg (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (sInfAlg (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have zzImpl : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := pderivGt _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (derivationInProof (matrixInProof_123 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (MumfordTateBounds.hasDerivAtGtEval g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => zzImpl p (by omega) ((abs_neg _).trans_le ((b1Impl i j).trans pPImpl))) s0.1 (zzImpl X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have q1Impl := (toNNRealSubmodule _ ((n2Impl _).2 (s1 i.modNat).1)).1 _ (inlInr_2 i.divNat) (dvd_mul_left _ _)
      have q2Impl := (toNNRealSubmodule _ ((n2Impl _).2 s0.1)).1 _ (inlInr_2 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 q1Impl.1 q2Impl.1).imp_right fun h => zzImpl (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (idealMvPowerSeries_2 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (idealMvPowerSeries_2 g))
      push_cast
      linarith [q1Impl.2, q2Impl.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (subIffLeExp M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (zzImpl (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (b2Impl.trans pPImpl) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ l2Impl r2)
  obtain ⟨q, v₀, U, q0, y1Impl, y2, hRLeY, maxInProof⟩ := c1 τ hr.1 v (fun l => matrixInProof_123 (A l)) D ((Z + 2) ^ e₄ + δ) hvImpl (fun l => ⟨(a1 l).1.1,
    (hDivNat l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have valuationLtOne_3 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, sizeInProof_2 b4Impl (pPImpl.trans valuationLtOne_3), sizeInProof_2 b3Impl (pPImpl.trans valuationLtOne_3), q0, y1Impl.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), wordInProof hRLeY he, maxInProof⟩
end OptimalSubvarieties.ThetaValueBounds
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (closedBallMembership IsSymmSubCondition sInfAlg rtImpl ht MvPolynomialAevalCondition submoduleField)
open ThetaFunctions (subalgebraEnd_2 isAlgebraicIff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem finrankLeArithmeticAction (x : Ext) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (hq : EffectiveLieBounds.ElimCardContainsSpecialLinear_3) {M R₀ : ℕ} (valuationLtOne : EffectiveLieBounds.TwoFamGenSymData g M) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (hMBound_19 : M ≤ R₀) : ∃ a : ℕ, a ≤ SiegelOptimalBounds.E 4 R₀ ∧ ∀ (T : Pt (g + r)) (k : ThetaGaloisOrbits.snocLast) [NumberField k]
    y (γ : submoduleAddSubmonoid (g + r)) (X : ℕ), MvPolynomialAevalCondition M T k y → baseVarInProof γ → arithmeticActionImpl γ.1 T ∈ detEqUniv g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', FiniteDimensionalMvPolynomial M (arithmeticActionImpl γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, hAevalEqDFunLike, hq⟩ := hq g M valuationLtOne r R₀ hB₀ β β' hMBound_19
  obtain ⟨_, _, valuationLtOne⟩ := valuationLtOne
  have off := (x.b.2.2.2.2.1 g r M _ _ valuationLtOne).off
  refine ⟨(Fintype.card (elimAddCases g r M) + 1) * 3 ^ c, (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun T k _ y γ X ⟨hT, aevalIdentity_14, hy⟩ hγ hT' hX => ?_⟩
  clear β β' hMBound_19 hAevalEqDFunLike hB₀
  have ne : ∀ T ∈ detEqUniv g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : SubmoduleMatrixCondition k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, aevalIdentity_14, rk⟩ ((x.matrixIdentity_5.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have y0Impl := (cardNonneg_7 h0 (ne T hT) hy).1
  have b1Impl := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : ThetaGaloisOrbits.AlgImpl (co M (arithmeticActionImpl γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ sInfAlg (co M (arithmeticActionImpl γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have b2Impl := (I.algLeCard h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (elimAddCases g r M))
  refine ⟨y0Impl, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem extSubmoduleField_3 : Ext → submoduleField → PolynomialMonicCondition → EffectiveLieBounds.ElimCardContainsSpecialLinear_3 → ContainsSpecialLinearNumberField_4 → ElimCardContainsSpecialLinear → ContainsSpecialLinearSubmodule_4 → MorGtMulMembershipCondition → SubmoduleSubringCondition_4 → ContainsSpecialLinearSubmodule_10 → PolynomialIdentityLieCondition → NumberFieldFinrankCondition_211 := by
  intro x h0 h1 hq betaInProof_2 beta c2 existsUnivFilter triMem betaInProof_3 mvPolynomialEqDet g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, -, sizeInProof, modelInProof_3, -⟩ := x.matrixIdentity_5
  obtain ⟨e₁, hAevalEqDFunLike, mvPolynomialEqDet⟩ := mvPolynomialEqDet g M b₀ lx r R₀ β β'
  obtain ⟨G, -, valuationLtOne, -⟩ := lx
  have hB₀ := (SiegelOptimalBounds.containsSpecialLinearLeR G).1.mono β
  have hWithReducible_3 := (SiegelOptimalBounds.containsSpecialLinearLeR G).2.trans β
  have hMBound_19 := G.le.1.trans β
  obtain ⟨c, -, -, polynomialEqMvPolynomial, -, -, -, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  rw [← polynomialEqMvPolynomial] at mvPolynomialEqDet
  obtain ⟨a, hValuePos_27, pr⟩ := finrankLeArithmeticAction x h0 h1 hq valuationLtOne hB₀ hWithReducible_3 β' hMBound_19
  obtain ⟨e₂, hCardEqPolynomialIdentity, c2⟩ := c2 g r R₀ hB₀ hWithReducible_3 β'
  obtain ⟨e₃, hCardEqPolynomialIdentity_2, beta⟩ := beta g M valuationLtOne r R₀ hB₀ hWithReducible_3 β' hMBound_19
  obtain ⟨e₄, hFinrankEqBy_7, betaInProof_2⟩ := betaInProof_2 (r * r) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hFinrankEqBy_7
  obtain ⟨e₅, hLeRflIdentity_8, betaInProof_3⟩ := betaInProof_3 g r R₀ hB₀ hWithReducible_3 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (idealMvPowerSeries_2 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, hFinrankEqRepeat, he⟩ := MulIdentityMvPolynomialCondition.isNonarchimedeanIff (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW hZImpl hY hp; beta_reduce; repeat' first | (with_reducible first | exact OptimalSubvarieties.MulIdentityMvPolynomialCondition.idImpl | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.const | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.add | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.mul | apply OptimalSubvarieties.MulIdentityMvPolynomialCondition.pow) | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))
  refine ⟨e, hFinrankEqRepeat, fun T k _ y hy => ?_⟩
  clear β β' hWithReducible_3 hMBound_19 hValuePos_27 hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8 hFinrankEqRepeat hB₀ polynomialEqMvPolynomial G
  obtain ⟨γ, hγ, hr⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨y0Impl, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, symplecticGroupSymplecticDet_2 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr y0Impl valuationLtOne red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticActionImpl γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace hZImpl := congrFun hZImpl X
  replace hW := congrFun hW X
  beta_reduce at hp hY hZImpl hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, b1Impl, b2Impl, b3Impl, mU⟩ := mvPolynomialEqDet T' k' X hr hk
  clear mvPolynomialEqDet
  rw [← hp] at b1Impl b3Impl
  replace b2Impl : ∀ i j, |v₀ i j| ≤ p := fun i j => (b2Impl i j).trans_eq (by exact_mod_cast hp.symm)
  have pV : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p b3Impl
  obtain ⟨n, n0, normIff, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (wordInProof b3Impl (by omega))
    (starIdentity_10 f.frameInProof_5 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, addSubmonoidInProof_2, hK⟩ := finiteDimensionalLeFinrank_5 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * intermediateFieldBound T' (algebraMapIdentity_5 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := betaInProof_2 K Z _ (Nat.cast_le.2 (addSubmonoidInProof_2.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta betaInProof_2 hK addSubmonoidInProof_2
  obtain ⟨q', s₀, L, q1Impl, d1, d2, d3, matrixInProof_89⟩ := c2 (intermediateFieldBound T' (algebraMapIdentity_5 q v₀)) W n n0 (by omega) (((maxLeMaxRightMap g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (cardBound_164 hr q0 b2Impl i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := triMem g r _ 𝔩 U L hl ⟨((f.frameInProof_5 g).2.2.2.2 _ hr.2.1.1).1.2.1, matrixInProof_89.2.1, mU.1, matrixInProof_89.2.2.1⟩
  obtain ⟨𝔢, hSubmoduleSubalgebraEnd⟩ : ∃ 𝔢 : Submodule ℚ (matrixSymplecticGroup g ℚ), (𝔢 : Set (matrixSymplecticGroup g ℚ)) = subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (mulEqDiagonal (SiegelModularVarieties.subDep (rankLeMinpoly T')))), Set.ext fun a => (subalgebraEndIffSubDep f hr.2.1.1 a).symm⟩
  rw [← hSubmoduleSubalgebraEnd] at A2 s2
  refine betaInProof_3 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submoduleSpanMono_3 s1' pV) (submoduleSpanMono_3 s2 pV) (wordInProof b3Impl (by omega))
    (wordInProof d3 (by omega)) q0 (by omega) q1Impl (by omega) (fun i j => (b2Impl i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [algebraMapIdentity_5, q1Impl.ne'] using matrixInProof_89.1.apply i j
  · rw [closedBallMembership, lieEqSubDep m1]
    exact (normalizerInProof_2 sizeInProof modelInProof_3 (mulMembership_14 prodEqMul _ matrixInProof_89.1) (existsUnivFilter g r T' hr.1 _ U _ L mU matrixInProof_89) A).trans (A2 _)
end OptimalSubvarieties.ThetaValueBounds
end
