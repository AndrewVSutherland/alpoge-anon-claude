import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearValuation
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MumfordTateHeights.EffectiveLieBounds.HTZpowMem
import P.MumfordTateHeights.EffectiveLieBounds.HTZeroLeTwo
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem addGtValuationCondition (E : Ext) (h0 : submoduleField) (wt : kroneckerMapTraceEnd) (zilberPinkHeightsIdentity : ThetaGaloisOrbits.NumberFieldValuationSubringCondition_2) (hCardBound_3 : LieCondition) {M j R₀ : ℕ} (l : ThetaGaloisOrbits.Lw g M) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : ThetaGaloisOrbits.SubNumberFieldCondition_4 j R₀ g r M fun _ T' O => ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O) :
    ThetaGaloisOrbits.SubNumberFieldCondition_4 (j + 2) (SiegelOptimalBounds.E 1 R₀) g r M fun _ T' O => ValuationCondition_3 M T' O := by
  obtain ⟨cc, mapMapEvalEq, rc⟩ := rc
  obtain ⟨_, _, valuationLtOne, -⟩ := l.2.1 g (.inl rfl)
  have submoduleInProof_8 := E.b.2.2.2.2.1 g r M _ _ valuationLtOne
  have M0 := valuationLtOne.maxIdentity.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (elimAddCases g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have morGt_2 := (((ElimInlCondition_2.const 3).mul ((ElimInlCondition_2.const q).pow 2)).mul ElimInlCondition_2.idImpl).add ElimInlCondition_2.starIdentity
  have completionInProof_5 := (((ElimInlCondition_2.const (Fintype.card (Ox r → toLexInProof g M))).mul (((ElimInlCondition_2.starIdentity.mul morGt_2).add ElimInlCondition_2.ackMembership).pow (Fintype.card (PrimrecConstCondition r)))).mul
    (morGt_2.mul ((morGt_2.mul morGt_2).mul (ElimInlCondition_2.ackMembership.add ((ElimInlCondition_2.const q).mul (ElimInlCondition_2.starIdentity.mul morGt_2)))))).add ElimInlCondition_2.ackMembership
  obtain ⟨matrixInProof_81, freeChooseBasis, hMatrixRepeat⟩ := completionInProof_5.matrixAckMembership (c' := SiegelOptimalBounds.iteratedTower 40 R₀) ((by rw [← eq]; repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12) : SiegelOptimalBounds.Le 40 (SiegelOptimalBounds.E 0 R₀) _) hR)
  replace completionInProof_5 : ElimInlCondition_2 matrixInProof_81 _ := hMatrixRepeat
  replace freeChooseBasis : ∀ i, SiegelOptimalBounds.Le (i + 40) (SiegelOptimalBounds.E 0 R₀) matrixInProof_81 := fun i _ => freeChooseBasis.trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (Nat.le_add_left _ _) _)
  have pW := (((ElimInlCondition_2.const 3).mul ElimInlCondition_2.idImpl).mul completionInProof_5).pow cc
  obtain ⟨c, toAffinePoint, hc⟩ := ((((pW.add (completionInProof_5.mul pW)).add (ElimInlCondition_2.const M)).add ((ElimInlCondition_2.const 3).mul morGt_2)).add
    (((ElimInlCondition_2.const 3).mul ElimInlCondition_2.idImpl).mul completionInProof_5)).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by rw [← eq]; repeat' first | exact freeChooseBasis _ | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  clear freeChooseBasis hMatrixRepeat eq
  refine ⟨c, toAffinePoint, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, n2Impl⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc n2Impl
  have subfieldInProof_4 : 0 ≤ F := (Nat.cast_nonneg n).trans n2Impl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℝ, Fintype.card (Ox r → toLexInProof g M) * (2 * F + 1) ^ Fintype.card (PrimrecConstCondition r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [hZImpl] at hc
  have SubmoduleMatrixCondition_2 : 1 ≤ Z := hZImpl ▸ le_add_of_nonneg_left (by positivity)
  have BallEncardCondition : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, addBound_13, rc⟩ := rc _ BallEncardCondition
  have submoduleInProof_24 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc submoduleInProof_24
  have insertUniv : 0 ≤ Z * W := by positivity
  have hCastNonnegIdentity_6 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (SiegelOptimalBounds.addBound_13 (hR.E 1) (SiegelOptimalBounds.rBound 1 R₀) toAffinePoint (by linarith) (by linarith)
    (by push_cast; linarith) addBound_13), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have y0Impl := valueNonneg_2 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧
      (ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : PrimrecConstCondition r → ℤ) O, (∀ m, |a m| ≤ n) → subalgebraInProof_7 M T' k c a O → Q O → detNeAlgebraMap g (Submodule.span ℚ {kkImpl a}) ≤ lieInProof_2 𝔲 T' →
        ∀ T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T',
        ∀ (K : snocLast) [NumberField K] z z', MvPolynomialAevalCondition M T₁ K z → MvPolynomialAevalCondition M T₁' K z' → submoduleInProof_3 K (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T₁))
          (rtImpl (co M T₁')) O ∧ ValuationCondition_3 M T₁' O ∧ ¬ DimFinrankCondition M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ ValuationCondition_3 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w1Impl H
    refine submoduleInProof_181 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := heightIdentity_5 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w2Impl := submoduleCard_10 (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => prodLeProdPowLePowLeftLe ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (aevalIdentityEqHeight h0 k (y' i) ▸ aevalIdentityBound_3 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have submoduleExpSym := submoduleCard_10 (Q := fun O => ∃ c, ∃ a : PrimrecConstCondition r → ℤ, (∀ m, |a m| ≤ n) ∧ NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ subalgebraInProof_7 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : PrimrecConstCondition r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ subalgebraInProof_7 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => submoduleInProof_181 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine prodLeProdPowLePowLeftLe (submoduleGtSubalgebra E h0 wt (by linarith) submoduleInProof_24 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨b1Impl, b2Impl, b3Impl, -, π, b4Impl, pointSubmoduleLePow, phiInProof⟩ := b
        obtain ⟨_, s, rfl⟩ := (isUnitIff E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (OptimalSubvarieties.subDep T').smul_mem (t * 2) (zilberPinkHeightsIdentity g M l r T' k y' O π p.1 _ p.2 hT' b1Impl b2Impl b4Impl pointSubmoduleLePow
          (((subalgebraIsSymm p.2).map _).smul _) b3Impl fun o => ⟨idealSpanIdentity_22 p.2 o, phiInProof o⟩)
        rw [mulIdentity_42 _ _ _ _ _ E.matrixIdentity_5.1, smul_smul] at this
        exact le_sup_left (b := detNeAlgebraMap g 𝔲) (by simpa [kkImpl] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine prodLeProdPowLePowLeftLe (submoduleInProof_236 wt M0 (submoduleInProof_114 wt w1Impl (submoduleInProof_114 wt (prodLeProdPowLePowLeftLe w2Impl (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (valueNonneg_2 y') (Nat.cast_nonneg n)))) submoduleExpSym fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (addBound_387 y0Impl (by linarith) SubmoduleMatrixCondition_2 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, genIdentity, hQ⟩, valuationInProof_88⟩
      refine or_iff_not_imp_left.2 fun oneLtValuation => or_iff_not_imp_left.2 fun closedBallMembership => ?_
      obtain ⟨π, isUnitInProof_122, hAlgebraMapNeZero_2, primrecSucc⟩ := valuationIdentity_110 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => hAlgebraMapNeZero_2 (Subtype.ext x)
      have toAffinePoint : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (submoduleInProof_8.off T' hT'.1).2 o
          have : Nonempty (toLexInProof g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using toAffinePoint
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => primrecSucc (y' (isIntegrallyClosedMvPolynomial s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => closedBallMembership ⟨_, ne none (some m), π, isUnitInProof_122, ?_⟩,
        le_of_not_gt fun x => closedBallMembership ⟨_, ne (some m) none, π, isUnitInProof_122, ?_⟩⟩, mv, ⟨valuationInProof_88, genIdentity, hs, fun z => oneLtValuation ⟨mv, ⟨genIdentity,
          notValuationLeAntisymm hs v0 ha' (zero_mem _) fun m => by simp [idealSpan_2, z]⟩, hQ⟩, π, isUnitInProof_122, hAlgebraMapNeZero_2, ha'⟩, hQ⟩
      · rw [hT'.2.2, rtImpl, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) isUnitInProof_122.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) isUnitInProof_122.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← hZImpl]
      push_cast
      calc _ ≤ Fintype.card (Ox r → toLexInProof g M) * (2 * F + 1) ^ Fintype.card (PrimrecConstCondition r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => prodLeProdPowLePowLeftLe (key (fun _ => True) (prodLeProdPowLePowLeftLe (r1.resolve_right fun x => nb
      (candLe x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun subringInProof_24 => key _ (r2.resolve_right fun x => subringInProof_24
      (subInProof_107 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (submoduleMemSup hu (submoduleSpanInProof_23 a)) p p').1.resolve_right fun x => nb (candLe
      (lieTCondition E hCardBound_3 hu (submoduleSpanInProof_23 a) (submoduleSpanInProof_22 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : kkImpl a ∈ 𝔲 := by_contra fun mulIdentity_16 => subringInProof_24 ⟨_, (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submoduleSpanInProof_23 a)).2.1,
    fun X x => ⟨x.1, integralBoundBound_2 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := polynomialEqEval E hT'.1 (S := matrixInProof_23 ℂ (kkImpl a)) (((subalgebraIsSymm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (integralBoundIffSubmoduleMatrix E).1 (sub ⟨x, (integralBoundIffSubmoduleMatrix E).2 ⟨_, submoduleMatrixMembership (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, bIdentity_2 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1] at e'
      exact mulIdentity_16 (aMemU (e'.2.2.2 ▸ s)),
    subringEqSupport ((toSubmoduleInProof_4 E (submoduleSpanInProof_23 a)).2 _ (wordInProof (submoduleSpanInProof_22 ha) (Nat.le_add_right _ _)))⟩
  have l2Impl := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, b3Impl, -, π, -, pointSubmoduleLePow, phiInProof⟩ := b
  have no := hQ.resolve_right (notValuationLeAntisymm b3Impl ((map_ne_zero _).2 fun x => pointSubmoduleLePow (Subtype.ext x)) phiInProof (𝔲.smul_mem _ hk) (idealSpanIdentity_22 a))
  exact prodLeProdPowLePowLeftLe ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => subringInProof_24 (nilToSubmodule E hu l2Impl (submoduleSpanInProof_22 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (submoduleSubmoduleMembership_2 E (fun γ h => ((submoduleInProof_8.mem γ).1 h).1) hT'.1
      ⟨w.1, integralBoundBound_2 (matrixBound_15 E l2Impl) w.2⟩ ⟨w'.1, integralBoundBound_2 (matrixBound_15 E l2Impl) w'.2⟩ o)⟩) le_rfl
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem impAddLeAddRight {j j' b b' M : ℕ} {P} (h : ThetaGaloisOrbits.SubNumberFieldCondition_4 j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : ThetaGaloisOrbits.SubNumberFieldCondition_4 j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((SiegelOptimalBounds.stepIffWIdentityLe j (Nat.add_le_add_right hb _)).trans (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe hj _)), y.2⟩⟩
theorem existsSubNumberField (h0 : submoduleField) (wt : kroneckerMapTraceEnd) (gc : MvPolynomialCondition) {M c2 j R₀ : ℕ} (M0 : 0 < M) (h8Impl : 8 ∣ M) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hM : M ≤ R₀)
    (b2Impl : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (elimAddCases a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, ThetaGaloisOrbits.SubNumberFieldCondition_4 j R₀ a r M (fun _ _ _ => True) ∧ FromBlocksMetricCondition a M)
    (d2 : ∀ (X : ℝ) (T : Pt (g + r)) (k : snocLast) [NumberField k] y, 2 ≤ X →
      MvPolynomialAevalCondition M T k y → ArtinLSeriesCarrier X T → ∃ g₀ < g, ∃ (T₀ : Pt (g₀ + r)) (subInProof_23 : Sub r) (k₀ : snocLast) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ MvPolynomialAevalCondition M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      IsSymmSubCondition subInProof_23 ∧ ∀ (σ : ℂ ≃+* ℂ) T' imageInProof_22 𝔲 (Y : ℝ), IsSymmSubCondition 𝔲 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' →
      F.ClosedConditionDimCondition_2 (detEqUniv g₀ r) (OptimalSubvarieties.co M) σ T₀ imageInProof_22 → LieTCondition (𝔲 ⊔ subInProof_23) Y imageInProof_22 T₀ → LieTCondition 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ SiegelOptimalBounds.iteratedTower 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', IsSymmSubCondition 𝔲 → MvPolynomialAevalCondition M T k y →
      MvPolynomialAevalCondition M T' k y' → ArtinLSeriesCarrier A T' →
      submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ LieTCondition 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, b1Impl, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, mulSumProdUnivTwo, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (elimAddCases a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := ElimInlCondition_2.idImpl.pow c2
  have pW := (((((ElimInlCondition_2.const q).add ElimInlCondition_2.ackMembership).pow 2).mul (pE.pow 4)).mul ElimInlCondition_2.idImpl).pow c1
  obtain ⟨c, toAffinePoint, hc⟩ := (((ElimInlCondition_2.ackMembership.add ((pE.pow 3).mul pW)).add (ElimInlCondition_2.const M)).add ((ElimInlCondition_2.idImpl.add pW).pow c2)).matrixAckMembership (SiegelOptimalBounds.aBound_11 hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨c, toAffinePoint, fun A A2 𝔲 T T' k _ y y' hu hT hT' comapInProof => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear toAffinePoint hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have E1Impl : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have BallEncardCondition : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ E1Impl)))
  have hn := fun h₁ n => mulBoundInProof_96 (h₁ := h₁) (n := n) E1Impl q0 (valueNonneg_2 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans BallEncardCondition) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc BallEncardCondition hn
  have submoduleInProof_24 : 0 ≤ A' ^ c1 := by positivity
  have uniformPointsIffValuationSubring : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have IsOpenConvexCondition : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have y0Impl := div_nonneg (valueNonneg_2 y) (zero_le_two.trans A2)
  refine prodLeProdPowLePowLeftLe (submoduleInProof_236 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (submoduleInProof_181 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := findLeB le
  have := existsNumberFieldFinrank (IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))))
  obtain ⟨a, elimMono, T₀, subInProof_23, k₀, _, y₀, hLe_70, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))))
    (fun i => ⟨rtImpl (OptimalSubvarieties.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ comapInProof
  obtain ⟨S, hS, idealMvPowerSeries_4⟩ := logLeFinrank hLe_70 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (heightIdentity_5 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans E1Impl))
  have evalEqZero_3 : ∀ {O σ}, IsAlgebraicValuationCondition O σ → O.valuation (M : ℂ) = 1 → (rtImpl (OptimalSubvarieties.co M T') = fun i => σ (rtImpl (OptimalSubvarieties.co M T) i)) →
      σ.symm (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ∧ ∀ i, σ.symm (rtImpl (OptimalSubvarieties.co M T') i) = rtImpl (OptimalSubvarieties.co M T) i := fun i v e =>
    ⟨mvPolynomialIdentity_120 (surjectiveIsAlgebraic i) M0 h8Impl v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine prodLeProdPowLePowLeftLe (submoduleCard_10 wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, IsAlgebraicValuationCondition O σ ∧
      (rtImpl (OptimalSubvarieties.co M T') = fun i => σ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => submoduleInProof_181 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := valueNonneg_2 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := evalEqZero_3 i₂ v₂ e₂
    obtain ⟨imageInProof_22, -, -, cjImpl⟩ := gc a r M M0 (ih a elimMono).2 σ₂.symm (mvPolynomialIdentity_72 M0 z₂) T₀ h₀.1
    have polynomialEqMvPolynomial : ∀ i, rtImpl (OptimalSubvarieties.co M imageInProof_22) i = σ₂.symm (y₀ i) := fun i => by rw [mulDivMulLeftEq cjImpl.2.2, colIdentityIdentity_3, h₀.2.2]
    obtain ⟨K, submoduleZMod_8, hXIdentity_3, addSubmonoidInProof_2, toAffinePoint_10⟩ := pairEqBase k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨idealMvPowerSeries_4 σ fun a ha => hσ a (le ha), idealMvPowerSeries_4 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := kMembership σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := existsNumberFieldFinrank K
    obtain ⟨B, -, hB⟩ := hc0 a elimMono A' BallEncardCondition
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a elimMono)
    rcases (hB (𝔲 ⊔ subInProof_23) imageInProof_22 T₀ K (fun i => ⟨_, toAffinePoint_10 (.inr i)⟩) (fun i => ⟨_, toAffinePoint_10 (.inl i)⟩) (submoduleMemSup hu hu₁)
      ⟨cjImpl.2.1, hXIdentity_3 hT.2.1, fun i => (polynomialEqMvPolynomial i).symm⟩ ⟨h₀.1, hXIdentity_3 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine prodLeProdPowLePowLeftLe (((wt k).2.2.2 K _ _ (S.card * S.card) hXIdentity_3).2 (addSubmonoidInProof_2.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [polynomialEqMvPolynomial, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact heightIdentity_5 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a elimMono.le)
    · refine absurd (candLe (tr σ₂.symm T imageInProof_22 𝔲 _ hu z₂ ⟨hT'.1, hT.1, simpAllOneNeZero ?_⟩ cjImpl (candLe n up)) ?_) nb
      · rw [colIdentityIdentity_3]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, idealMvPowerSeries_4 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := intermediateFieldAdjoin_4 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(evalEqZero_3 i v e).1.trans (evalEqZero_3 i₁ v₁ e₁).1.symm, ((evalEqZero_3 i v e).2 j).trans ((evalEqZero_3 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem addGtTrue (E : Ext) (h0 : submoduleField) (wt : kroneckerMapTraceEnd) (zilberPinkHeightsIdentity : ThetaGaloisOrbits.NumberFieldValuationSubringCondition_2) (hCardBound_3 : LieCondition) (rc : ThetaGaloisOrbits.ContainsSpecialLinearValuation) (fractionRingAlgebraMap : ThetaGaloisOrbits.ContainsSpecialLinearNumberField_2) (d1 : ThetaGaloisOrbits.ContainsSpecialLinearSubCondition_2)
    (d2 : ThetaGaloisOrbits.ElimCardContainsSpecialLinear_2) {M R : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, ThetaGaloisOrbits.Lw a M ∧ ThetaGaloisOrbits.ContainsSpecialLinearCharZero_6 a r M R) → ThetaGaloisOrbits.SubNumberFieldCondition_4 31 (SiegelOptimalBounds.iteratedTower (198 * (g + 1)) (SiegelOptimalBounds.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have valuationLtOne : ∀ a ≤ g, TwoFamGenSymData a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (valuationLtOne g le_rfl).elim fun _ x => x.elim fun _ y => y.maxIdentity.1
  have matrixInProof_23 : ∀ a ≤ g, Fintype.card (elimAddCases a r M) ^ 2 ≤ SiegelOptimalBounds.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 70) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  have u0 := SiegelOptimalBounds.xBound (198 * g) (SiegelOptimalBounds.E 71 R)
  have u1 := u0.trans (SiegelOptimalBounds.xBound 99 _)
  have normLeC := addGtValuationCondition E h0 wt zilberPinkHeightsIdentity hCardBound_3 l (hR.E 70) (SiegelOptimalBounds.cardLeMinpoly _ hg) (SiegelOptimalBounds.cardLeMinpoly _ hr) (SiegelOptimalBounds.cardLeMinpoly _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [SiegelOptimalBounds.addIdentity_3] at normLeC
  obtain ⟨c2, b2Impl, d2⟩ := d2 g M valuationLtOne r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := existsSubNumberField h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).mapDomainEqDegree _)
    ((SiegelOptimalBounds.cardLeMinpoly _ hM).trans u0) ((SiegelOptimalBounds.up b2Impl).trans u0) (fun a ha => (matrixInProof_23 a ha).trans u0)
    (fun a ha => ⟨impAddLeAddRight (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) _), (valuationLtOne a ha.le).elim fun _ x => x.elim fun _ y => y.overSpec⟩) d2
  obtain ⟨cbImpl, bbImpl, normLeC⟩ := normLeC
  obtain ⟨cd, valuationLePow, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, b1Impl, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, mulSumProdUnivTwo, hq⟩ : ∃ q ≤ SiegelOptimalBounds.E 71 R, Fintype.card (elimAddCases g r M) ^ 2 ≤ q := ⟨_, le_rfl, matrixInProof_23 g le_rfl⟩
  replace bbImpl := bbImpl.trans u1
  replace valuationLePow := (SiegelOptimalBounds.up valuationLePow).trans u1
  replace b1Impl := (SiegelOptimalBounds.up b1Impl).trans u1
  replace mulSumProdUnivTwo := mulSumProdUnivTwo.trans u1
  have p1 := ((ElimInlCondition_2.const q).add ElimInlCondition_2.ackMembership).mul ElimInlCondition_2.idImpl
  obtain ⟨c, toAffinePoint, hc⟩ := ((((p1.pow cbImpl).add (p1.pow cd)).add (((p1.pow cd).add ElimInlCondition_2.idImpl).pow cp)).add
    (p1.add (((p1.pow cd).add ElimInlCondition_2.starIdentity).pow c1))).matrixAckMembership (SiegelOptimalBounds.aBound_11 (((hR.E 71).mapDomainEqDegree (198 * g)).mapDomainEqDegree 99) (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  rw [SiegelOptimalBounds.addIdentity_19, SiegelOptimalBounds.addIdentity_19, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at toAffinePoint
  clear bbImpl valuationLePow b1Impl mulSumProdUnivTwo bp b2Impl u1 u0 matrixInProof_23
  refine ⟨c, toAffinePoint, fun A A2 => ?_⟩
  replace toAffinePoint := fun x y B => SiegelOptimalBounds.addBound_13 (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).mapDomainEqDegree _) (SiegelOptimalBounds.xBound _ _) toAffinePoint
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have BallEncardCondition : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have uniformPointsIffValuationSubring : 0 ≤ (((q : ℝ) + 1) * A) ^ cbImpl := by positivity
  have IsOpenConvexCondition : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have InlIdentityReprCondition : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have IdealMvPolynomialCondition_2 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace toAffinePoint := fun B => toAffinePoint (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le IdealMvPolynomialCondition_2).trans (by linarith))
  obtain ⟨B, addBound_13, normLeC⟩ := normLeC _ BallEncardCondition
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, toAffinePoint B addBound_13, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear toAffinePoint addBound_13
  have y0Impl := valueNonneg_2 y
  rcases fractionRingAlgebraMap _ BallEncardCondition T' k y' hT' with w | comapInProof
  · have key : ∀ Q : ValuationSubring ℂ → Prop, submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧
        ValuationCondition_3 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ cbImpl) →
        submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      submoduleInProof_181 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => prodLeProdPowLePowLeftLe (submoduleInProof_114 wt h w fun O _ x =>
        (em (ValuationCondition_3 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (heightIdentity_5 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans BallEncardCondition)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := normLeC 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => prodLeProdPowLePowLeftLe (key (fun _ => True) (prodLeProdPowLePowLeftLe h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => candLe h (by linarith),
      r2.imp (key _) fun h => subInProof_107 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (subSubmodule_2 comapInProof (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => prodLeProdPowLePowLeftLe h (fun _ x => x.1) ?_) fun h => candLe h (by linarith),
      .inr (subInProof_107 (d1 _ 𝔲 hu T' hT'.1 comapInProof) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left y0Impl (by linarith : 0 < A) (le_add_of_nonneg_left IsOpenConvexCondition)
    linarith
end OptimalSubvarieties.EffectiveLieBounds
end
