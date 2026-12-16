import P.SiegelModularVarieties.AnalyticDiscs.AdjoinMembershipEqCoeffMembership
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open SiegelModularVarieties.InrInlCondition
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (tLeNatAbs LamTwoExpToSubmoduleData ArtinLSeriesCarrier_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem continuousSubmoduleInProof {G : ℕ} : Continuous (isTranscendenceBasisEqTrdeg : Pt G → submoduleInProof_9 G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem shortUniqGenIdentity (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (dbImpl : MapsToCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition)
    (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition) (prodEqOne : AnalyticOnNhdMapsToCondition_3) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition)
    (hCardBound_3 : LieCondition) (shortUniq : MvPolynomialSubgroupCondition_44) (withReducibleInProof_7 : MvPolynomialSubgroupCondition_26) (genIdentity : ArtinLSeriesCarrier_2) : MvPolynomialSubgroupEquivCondition_2 := by
  intro g r c₀ d _
  obtain ⟨c₁, shortUniq⟩ := shortUniq
  obtain ⟨c₂, g2⟩ := existsLamBaseVar l1 l2Impl prodEqMul maxLeMaxRightMap modelInProof g r
  obtain ⟨c₃, continuousLinearMapInProof⟩ := existsLamBaseVar l1 l2Impl prodEqMul maxLeMaxRightMap modelInProof (g + g) (r + r)
  obtain ⟨c₄, genIdentity⟩ := genIdentity (g + g) (r + r) c₀
  obtain ⟨C, hC, bkImpl⟩ := existsArithmeticActionEqv l2Impl valuationEqOne_5 (g + r)
  obtain ⟨c, hc⟩ := powBoundInProof_732 c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz comapIffValuation => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, hmonImpl⟩ := adjoinMembershipEqCoeffMembership comapIffValuation l2Impl addBound_3 j2Impl hValuationSubringGtPowerSeries withReducibleInProof_5 dbImpl sumBound ht k4 mon coreInProof_8 prodEqMul maxLeMaxRightMap hCardBound_3 withReducibleInProof_7
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have hupImpl := fun p (hp : p ∈ S) => symSubgroupEquiv comapIffValuation maxLeMaxRightMap hCardBound_3 hp hW
  obtain ⟨s, y, n, β, mapsToIdentity, T, A, b, o, σ, a, k, P0, logInProof_154, indepInProof_38, hok, hc0, hR, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36, logHeightLeNum, hgen, hk, hch, hE⟩ :=
    shortUniq _ _ d e X h S Γ (zMod_14 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' comapIffValuation.size hz comapIffValuation.evalEqFderiv comapIffValuation.conn comapIffValuation.valuationInProof_11
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ pNeEval _ by
        rw [symEqLam, hlam]; exact lamMemAdd (comapIffValuation.detEqFromCols p hp).1 (lamInProof_27 (hupImpl p hp h2).1), fun γ p hp => by
        show _ = isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ.1.1 (sym (zMod_14 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [symEqLam, up, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap (baseVarInProof_7 comapIffValuation hCardBound_3 γ) (comapIffValuation.detEqFromCols p hp).1).2.2 _ (isSymmInProof_6 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← hlam] at hupImpl hY
  have analyticAtInProof : 0 ≤ lam := by rw [hlam]; positivity
  clear hlam
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have y0Impl : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have b2Impl : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have fromBlocksIdentity : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have k1Impl : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have mvPolynomialInProof : 0 ≤ K := by linarith
  have k2Impl : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le k1Impl k1Impl
  have hMulEqOneLeMulOfOneLeOfOneLe_7 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le k2Impl k2Impl
  have valueEqZero_52 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (cardGtSum (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → submoduleInProof_9 (subgroupEquiv g r) → submoduleInProof_9 (g + r) := fun j v => matrixGt_13 (ixImpl j) (zMod_14 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (tj j v) := fun j v => by
    simp only [F]; rw [symIdentity_24, symEqLam, lamIdentity_31]; rfl
  have cF : ∀ j v, F j v = isTranscendenceBasisEqTrdeg (up (lam + 1) (tj j v)) := fun j v => by rw [← sF, ((j2Impl _).2.1 _).1]
  have relIntermediateField : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analyticAtMatrixGt _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (tj j p.2.1) ∈ pNeEval (g + r) := fun p hp h2 j =>
    lamMemAdd (exactsBaseVarMem comapIffValuation hCardBound_3 hp j) (lamInProof_27 ((hupImpl p hp h2).2 j))
  have iooCarrier : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (tj j (submoduleInProof_13 γ.1 p.2.1)) = arithmeticActionImpl (ρ j γ).1 (up (lam + 1) (tj j p.2.1)) :=
    fun p hp γ j => by
      rw [submoduleEqArithmeticAction comapIffValuation withReducibleInProof_5 hCardBound_3 γ hp, up, up, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap ((comapIffValuation.grp γ).2.2 j) (exactsBaseVarMem comapIffValuation hCardBound_3 hp j)).2.2 _ (isSymmInProof_6 _)]
  have hWittVectorIdentity : ∀ i, ∀ u ∈ HsInProof, (mvPolynomialEqLam s y u, β i u) ∈ S := fun i => (P0.colIdentity i).2
  have hM := fun i j => prodEqOne (g + r) (mapsToIdentity i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (relIntermediateField j _).comp (analyticOnNhdGt_2 (P0.colIdentity i).1 u hu))
    (fun u hu => show sym _ ∈ pNeEval _ by rw [sF]; exact mF _ (hWittVectorIdentity i u hu) (logInProof_154 u hu) j) (P0.mapsToIdentity i).1 (coreCondition_26 comapIffValuation j _)
    fun u hu => by
      rw [(P0.mapsToIdentity i).2.2 u hu, submoduleInProof_13, sF, cF]
      exact congrArg isTranscendenceBasisEqTrdeg (iooCarrier _ (hWittVectorIdentity i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := hLogBound_36 0 (mem_ball_self hok.1)
  have r₀ := logHeightLeNum 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα realInProof_99 using (comapIffValuation.isIntegralDistinct W (by linarith) _ h₀ r₀).2
  replace realInProof_99 : ∀ j, Bd (Real.exp V₀) (grImpl (arithmeticActionImpl (α j).1 (tj j (σ 0).1))) := fun j =>
    xLePow (realInProof_99 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, tj j (σ 0).1 ∈ detEqUniv g r := exactsBaseVarMem comapIffValuation hCardBound_3 h₀
  have s₀ : ∀ j, up (lam + 1) (tj j (σ 0).1) ∈ pNeEval (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) b2Impl fromBlocksIdentity ((hupImpl _ h₀ n₀).2 j) (realInProof_99 j)
  have hEqvLam : ∀ i j (κ : submoduleAddSubmonoid (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (tj j (σ 0).1))
      (arithmeticActionImpl κ.1 (up (lam + 1) (tj i (σ 0).1))) → Bd (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    xLePow (bkImpl _ (s₀ i) _ (s₀ j) _ _ κ _ _ hMulEqOneLeMulOfOneLeOfOneLe_7 (f₀ i) (f₀ j) a) fin
  have frameInProof_97 : ∀ i j, up (lam + 1) (tj j (β i I).1) ∈ pNeEval (g + r) := fun i => mF _ (hWittVectorIdentity i I iMembership) (logInProof_154 I iMembership)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (tj j (σ 0).1)) (up (lam + 1) (tj j (β i I).1)) := fun i j => by
    have := hE i _ (matrixGt_13 (ixImpl j)) (fun v _ => analyticAtMatrixGt _ v) (mapsToMatrixGt (injectiveInProof_18 j))
    rw [hMulEqMulLeMulOfNonnegLeft_3] at this
    refine eqvInProof_10 ?_ (s₀ j) (frameInProof_97 i j) valueEqZero_52
    rw [← sF, ← sF]; exact this
  have mvPolynomialIff : ∀ i, (mapsToIdentity i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (powLeExp_11 0 (mapsToIdentity i) _ (by push_cast; linarith) (by linarith [(P0.mapsToIdentity i).2.1])).2
  have e2 : ∀ i j b, TendstoAtTopCondition (fun u => tj j (β i u).1) b → up (lam + 1) b ∈ pNeEval (g + r) ∧
      Eqv (K * K) (up (lam + 1) (tj j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := lamMemTendsto lam hb fun u hu => (hupImpl _ (hWittVectorIdentity i u hu) (logInProof_154 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (isTranscendenceBasisEqTrdeg (up (lam + 1) b)) ⟨show sym _ ∈ pNeEval _ by rwa [symIdentity_2 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, symIdentity_2 a1.1] at this
    exact ⟨a1, eqvE (e1 i j) (eqvInProof_10 this (frameInProof_97 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((mapsToIdentity i : ℝ) - 2)]) (mvPolynomialIff i))) mvPolynomialInProof mvPolynomialInProof⟩
  obtain ⟨δ, hδ, -, hAddStrictBound_2⟩ := (hCardBound_3 g r g r).2.1 _ _ (hα false) (hα true)
  have zMod_16 : ∀ p ∈ S, arithmeticActionImpl δ.1 (sym p.2.1) = boundedDegreeMembership (arithmeticActionImpl (α false).1 (tj false p.2.1)) (arithmeticActionImpl (α true).1 (tj true p.2.1)) :=
    fun p hp => by rw [← hAddStrictBound_2 _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp false) _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp true), ← (comapIffValuation.detEqFromCols p hp).2]
  have sh : ∀ t, tLeNatAbs (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [hMulEqMulLeMulOfNonnegLeft_3, tLeNatAbs, symEqLam, lamEqT]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := genIdentity Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, fromBlocksIdentity.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (comapIffValuation.detEqFromCols p hp).1,
      fun γ => ⟨baseVarInProof_7 comapIffValuation hCardBound_3 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp, symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := hmonImpl p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨hok, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := hLogBound_36 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (comapIffValuation.isIntegralDistinct _ (by linarith) _ hξ (logHeightLeNum m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hδ (comapIffValuation.detEqFromCols _ h₀).1).1
      have a2 := continuousLinearMapInProof _ (comapIffValuation.detEqFromCols _ h₀).1 lam _ δ hδ b2Impl fromBlocksIdentity (hupImpl _ h₀ n₀).1 (by
        rw [zMod_16 _ h₀] at a1 ⊢
        rw [((hCardBound_3 g r g r).1 _ _).2.2 a1]
        exact fromBlocksExacts (Real.exp_pos _).le (realInProof_99 false) (realInProof_99 true))
      show Bd _ (ofRealIdentity (sym (submoduleInProof_13 δ (a.β 0))))
      rw [symEqArithmeticAction j2Impl δ _ (hok.2.2 (by rw [hc0]; exact mem_ball_self hok.1)), hMulEqMulLeMulOfNonnegLeft_3, symEqLam]
      refine xLePow a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, mapsToIdentity, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.colIdentity, P0.all, P0.finrankBound_3, P0.mapsToIdentity,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => hEqvLam _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, b1Impl, b3Impl⟩ := key
      refine ⟨tLeNatAbs (lam + 1) b, distBoundMembership (tMembership_6 b1Impl) (isSymmInProof_6 _), ?_⟩
      refine (((continuousSym.add continuous_const).tendsto b).comp b3Impl).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, lamEqT]
    · have hu : (t : ℂ) * I ∈ HsInProof := by simpa [HsInProof] using ht
      show Bd _ (ofRealIdentity (sym (submoduleInProof_13 γ (F j (β i (t * I)).1))))
      rw [symEqArithmeticAction j2Impl γ _ (show sym _ ∈  pNeEval _ by rw [sF]; exact mF _ (hWittVectorIdentity i _ hu) (logInProof_154 _ hu) j), sF]
      exact g2 _ (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i _ hu) j) lam _ γ hγ (le_max_of_le_right b2Impl) (le_max_of_le_right fromBlocksIdentity)
        ((hupImpl _ (hWittVectorIdentity i _ hu) (logInProof_154 _ hu)).2 j) (xLePow a1 (le_max_left _ _))
  · have placeValuationIdentity : ∀ v : submoduleInProof_9 (subgroupEquiv g r), sym (matrixGt_13 (ixImpl j ∘ Fin.castAdd r) v) = rankLeMinpoly (tj j v) := fun v => symIdentity_24 _ v
    obtain ⟨b, b1Impl, b3Impl⟩ := (prodEqOne g (mapsToIdentity i) (fun u => matrixGt_13 (ixImpl j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analyticAtMatrixGt _ _).comp (analyticOnNhdGt_2 (P0.colIdentity i).1 u hu))
      (fun u hu => show sym _ ∈ pNeEval _ by rw [placeValuationIdentity]; exact (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i u hu) j).2) (P0.mapsToIdentity i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg rankLeMinpoly (submoduleEqArithmeticAction comapIffValuation withReducibleInProof_5 hCardBound_3 (T i) (hWittVectorIdentity i u hu) j)
        rw [(arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap ((comapIffValuation.grp _).2.2 j) (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i u hu) j)).2.1, h1] at a1
        rw [(P0.mapsToIdentity i).2.2 u hu, submoduleInProof_13, placeValuationIdentity]
        exact congrArg isTranscendenceBasisEqTrdeg a1).2.2.1 rfl
    exact ⟨sym b, b1Impl, ((continuousSym.tendsto b).comp b3Impl).congr fun t => placeValuationIdentity _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (tj j (σ 0).1)) (arithmeticActionImpl (ρ j γ).1 (up (lam + 1) (tj j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨oneMemPow, powBoundInProof⟩ := ((ch _ k a hok).1 _ (hch γ hγ)).2.2 _ (matrixGt_13 (ixImpl j)) (fun v _ => analyticAtMatrixGt _ v)
          (mapsToMatrixGt (injectiveInProof_18 j))
        have a2 : Eqv (2 ^ k) (sym (matrixGt_13 (ixImpl j) (a.β a.c))) (sym (matrixGt_13 (ixImpl j) (submoduleInProof_13 γ.1 (a.β a.c)))) :=
          ((ch _ k _ oneMemPow).1 _ powBoundInProof).2.1
        rw [symIdentity_24, symIdentity_24, symEqArithmeticAction j2Impl _ _ (hok.2.2 (mem_ball_self hok.1)), hc0, hMulEqMulLeMulOfNonnegLeft_3, symEqLam, lamIdentity_31] at a2
        have a3 : arithmeticActionImpl γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (submoduleInProof_13 γ.1 (σ 0).1)) := by
          rw [symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ h₀]
          exact (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap (baseVarInProof_7 comapIffValuation hCardBound_3 γ) (comapIffValuation.detEqFromCols _ h₀).1).2.2 _ (isSymmInProof_6 _)
        rw [a3, lamIdentity_31] at a2
        have a4Impl := (powLeExp_11 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have ackBound_2 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqvInProof_10 (κ := 2 ^ k) ?_ (s₀ j) (arithmeticActionEqA l2Impl _ (s₀ j)).1 (by nlinarith)
        rw [← iooCarrier _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqvE (eqvE (e1 i j) (eqvInProof_10 a2 (frameInProof_97 i j) (arithmeticActionEqA l2Impl _ (frameInProof_97 i j)).1 (mvPolynomialIff i)) mvPolynomialInProof mvPolynomialInProof)
          (eqvArithmeticAction_2 valuationEqOne_5 (eqvInProof_10 (eqvInProof (e1 i j)) (frameInProof_97 i j) (s₀ j) (by nlinarith)) (frameInProof_97 i j) (s₀ j) k2Impl _)
          (by linarith) (by linarith)
    refine ⟨hEqvLam j j _ a1, hEqvLam j j _ (eqvInProof ?_)⟩
    have a2 := eqvArithmeticAction_2 valuationEqOne_5 a1 (s₀ j) (arithmeticActionEqA l2Impl _ (s₀ j)).1 hMulEqOneLeMulOfOneLeOfOneLe_7 (ρ j γ)⁻¹
    rwa [(arithmeticActionEqA l2Impl _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticActionImpl κ.1 b) = arithmeticActionImpl κ.1 (up (lam + 1) b) from
      ((arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hκ h1.1).2.2 _ (isSymmInProof_6 _)).symm] at a3
    exact eqvE a3 (eqvArithmeticAction_2 valuationEqOne_5 (eqvInProof a2) a1 (s₀ false) k2Impl κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := toNNRealSubmodule
    simp only [← (comapIffValuation.detEqFromCols p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, a4Impl, ackBound_2⟩ =>
      ⟨a3, B, fun i j => (a4Impl i j).trans (Nat.cast_le.2 this), ackBound_2⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast n2Impl.trans (cardGtSum (n := X ^ c) (by push_cast; linarith))
    simp only [← zMod_16 p hp]
    exact le_trans powBoundInProof_3 (Submodule.span_mono fun _ ⟨a3, B, a4Impl, ackBound_2⟩ =>
      ⟨a3, B, fun i j => (a4Impl i j).trans (Nat.cast_le.2 this), ackBound_2⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (comapIffValuation.detEqFromCols p hp).2, ← (comapIffValuation.detEqFromCols q hq).2]
    exact addLePow _ ⟨q, hq, rfl⟩

end OptimalSubvarieties.ThetaGaloisOrbits
