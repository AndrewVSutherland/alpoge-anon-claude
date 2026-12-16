import P.MumfordTateHeights.ThetaValueBounds.Ext
import P.MumfordTateHeights.ThetaValueBounds.FractFractNonneg
import P.MumfordTateHeights.ThetaFunctions.CardMembershipHcomap

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem frameSubmonoid (f : Frame) : StdIntermediateFieldCondition := jSquaredOneApply f.hL1Impl f.frameInProof_26 (inrLeCard f.hL1Impl)
theorem submonoidInProof_34 (f : Frame) : submonoidInProof := cartanMatrixIdentity f.frameInProof_26 f.frameInProof_58 f.frameInProof_37 (frameSubmonoid f) (ThetaFunctions.MvPolynomialSubgroupCondition_7 ThetaFunctions.submoduleMatrix_30)
theorem frameFullCondition (f : Frame) : MvPolynomialTotalDegreeCondition_6 := liftExistsNatGe f.frameInProof_10 f.frameInProof_52 ThetaFunctions.Z.z1Impl
theorem fullCondition_7 (f : Frame) : MinpolyIdentitySubDepCondition := T.impLieMem f.hL1Impl f.hL3 f.frameInProof_5 f.frameInProof_10 f.frameInProof_13 f.frameInProof_19 f.frameInProof_16
theorem fullConditionValuationIdentity : ThetaFunctions.DerivationMvPowerSeriesCondition := ThetaFunctions.Z.z2Impl ThetaFunctions.residueIffSub ThetaFunctions.Z.z1Impl
theorem fullCondition_21 : ThetaFunctions.FullCondition := ThetaFunctions.e5 ThetaFunctions.analyticAtAnalyticAt ThetaFunctions.Z.z1Impl fullConditionValuationIdentity ThetaFunctions.toSubmoduleLieMem ThetaFunctions.e2 (ThetaFunctions.e3Impl cardMembershipHcomap_2 ThetaFunctions.valuationIdentity_8) (ThetaFunctions.e4 ThetaFunctions.valuationIdentity_8 ThetaFunctions.residueIffSub ThetaFunctions.expIdentity_5)

theorem sizeInProof_2 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : ThetaFunctions.MatrixDerivationCondition U X) (le : X ≤ Y) : ThetaFunctions.MatrixDerivationCondition U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem addBoundFrameSubmonoid_2 : ExtNumberFieldCondition := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have addBound_3 := f.frameInProof_10
  have dimInProof_2 := f.frameInProof_19
  have jSquaredOneApply := frameSubmonoid f
  have d0 := ThetaFunctions.finrankStrictBound
  have d3 := ThetaFunctions.D.mulIdentityCardGtLe
  have g2 := univIdentity_2 f.hL1Impl f.frameInProof_31 ThetaFunctions.pairIdentity
  have continuousLinearMapInProof := continuousLinearMapInProof dimInProof_2 f.frameInProof_35 jSquaredOneApply
  have impLieMem := fullCondition_7 f
  refine impInProof (dvdMulRightDvdMulLeftGt (f.frameInProof_26 g c c0) (submonoidInProof_34 f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, decayLog⟩ := decayLog f.mvPolynomialInProof_11 (ThetaFunctions.pairEqInt ThetaFunctions.finBasisUniv) g _ c 𝒯 B c0
  obtain ⟨κ, liftExistsNatGe⟩ := frameFullCondition f g c c0
  obtain ⟨a, e5⟩ := fullCondition_21 (idealMvPowerSeries_2 g)
  obtain ⟨c', c1, s4Impl⟩ := f.mvPolynomialInProof_11 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := HFCondition.isNonarchimedeanIff (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (idealMvPowerSeries_2 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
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

theorem subalgebraCoreCondition (base : SubringBaseCondition) (a1 : FromBlocksUCondition) (a4Impl : CoreConditionRingEquivCondition) (l2Impl : TendstoFilterCondition) (d : StdIntermediateFieldCondition) (g : ℕ) : PrimesPminLogPminData fun M => ∀ (τ : Pt g) k σ, subalgebraInProof M k τ →
    subgroupRingAut k σ → ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ CoreCondition (2 * M) (u (2 * M)) 1 := by
  have c2 := ThetaFunctions.MvPolynomialSubgroupCondition_7 ThetaFunctions.submoduleMatrix_30
  refine impInProof (dvdMulRightDvdMulLeftGt (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨modelInProof, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
