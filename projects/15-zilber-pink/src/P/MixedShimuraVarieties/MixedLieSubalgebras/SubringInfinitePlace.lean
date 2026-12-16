import P.MixedShimuraVarieties.MixedLieSubalgebras.MulIdentityElimBoundCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.CastCharZeroIntegerData
import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.PureShimuraVarieties.PolydiscPointCounting.Monotone

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F
open OptimalSubvarieties (detNeAlgebraMap baseVarInProof)
open OptimalSubvarieties.N (wSubsetX_2)
open PureShimuraBounds (mvPowerSeries_3 ContainsSpecialLinearImpl)
open PureShimuraBounds.K (monoMvPolynomial subgroupEquivEval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem impOfNatLe {K : Type} [CommRing K] {z : K} (h : PureShimuraBounds.IsAlgebraicSubringCondition R z) (l : R ≤ R') : PureShimuraBounds.IsAlgebraicSubringCondition R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem ofNatLeSubsemiringDep {D : Dt} (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => impOfNatLe (h.2.2 j) l⟩
theorem ofNatLeNatCastNatAbs_3 {D : Dt} (h : mvPowerSeries_3 D R) : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem submoduleSpanMono_6 {g : ℕ} {B : SubmoduleFinAttributeCandData g} (h : MixedShimuraBounds.genSubgroupEquiv B R) (l : R ≤ R') : MixedShimuraBounds.genSubgroupEquiv B R' :=
  ⟨ofNatLeSubsemiringDep h.1 l, ofNatLeSubsemiringDep h.2.1 l, ofNatLeSubsemiringDep h.2.2.1 l, fun i j k => impOfNatLe (h.2.2.2 i j k) l⟩
theorem submoduleSpanMono_5 {g M : ℕ} {ι : toLexInProof g M} (h : MixedShimuraBounds.repEqTop ι R) (l : R ≤ R') : MixedShimuraBounds.repEqTop ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, submoduleSpanMono_6 h.2 l⟩
theorem impOfNatLe_5 {D : Dt} {y} (h : PureShimuraBounds.mvPowerSeries D R y) (p : 0 < R) (l : R ≤ R') : PureShimuraBounds.mvPowerSeries D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    PureShimuraBounds.AppendBijTheory.impSubmodule u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem subringInfinitePlace (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (y₀ : SubgroupZModSpanIdentityDerivation) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (two : MeasurableSpaceMeasureCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity)
    {infinitePlaceInProof : ℕ} (hκ : infinitePlaceInProof ≤ 7) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition infinitePlaceInProof) (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (fderivGt : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) (ju : ModSpecTheory.InfinitePlaceClosedCondition_3 infinitePlaceInProof) : MixedShimuraBounds.BallCondition_11 := by
  rintro Φ 𝒮 pxImpl ⟨pd, mapDomainEqDegree, cn, existsMulAutConj⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R finiteTypeEqSpec
  have prodEqZero : MixedSiegelBounds.subringInProof infinitePlaceInProof g M := lv.mono hκ le_rfl
  have addLePow_2 : MixedSiegelBounds.subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := valuationLtOne g M prodEqZero
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1
  have mulBoundInProof : MixedShimuraBounds.genSubgroupEquiv B R := finiteTypeEqSpec.2
  have CoreConditionGeneralPosition : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1.1.1
  have grImpl : g + r ≤ R := finiteTypeEqSpec.1.1.2
  obtain ⟨𝔰, s0, s1, s2, s3Impl⟩ : ∃ 𝔰 : PureShimuraBounds.K.Sc, R = 𝔰.mvPolynomialInProof_3 0 ∧ (∀ j, Φ (𝔰.mvPolynomialInProof_3 j) = 𝔰.mvPolynomialInProof_3 (j + 1)) ∧ (∀ j, PureShimuraBounds.A 30 (𝔰.mvPolynomialInProof_3 j) ≤ 𝔰.mvPolynomialInProof_3 (4 + j)) ∧
      𝔰.mvPolynomialInProof_3 99 = PureShimuraBounds.casesZero Φ R := ⟨monoMvPolynomial pxImpl.grImpl.tosubmoduleCompletion mulBoundInProof.1.1, rfl, fun j => ((monoMvPolynomial pxImpl.grImpl.tosubmoduleCompletion mulBoundInProof.1.1).succImpl j).symm, fun j =>
    (PureShimuraBounds.K.powBoundInProof_5 pxImpl.grImpl.tosubmoduleCompletion (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → PureShimuraBounds.K.mulIdentity 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.mvPolynomialInProof_3 j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := And.intro (i le_rfl) (And.intro (i CoreConditionGeneralPosition) (And.intro (i (le_self_add.trans grImpl))
    (And.intro (i (le_add_self.trans grImpl)) (i mulBoundInProof.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (pxImpl.nm.nm B.D M R mulBoundInProof.1 ⟨M0, h3, CoreConditionGeneralPosition⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := pxImpl.red B.D _ (ofNatLeSubsemiringDep mulBoundInProof.1 (up 0))
  replace r2 := (r2 M M0 (CoreConditionGeneralPosition.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, subringInProof_71 (𝔰.mvPolynomialInProof_3 20) (valuationStrictBound γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := OptimalSubvarieties.PolynomialBounds.mvPolynomialEqAlgebraMap_4 a.G.f.coeffX a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 finrankIdentity_2 h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, impOfNatLe_5 w (M0.trans_le (CoreConditionGeneralPosition.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, hCardEqSubmonoid, hΓ⟩ := (OptimalSubvarieties.hFMembershipIdentity.basicInProof a.G a.l a.b).baseVarMemSubgroup (g := g) (r := r) M0 h2
  obtain ⟨T, gam_2, hT⟩ := PureShimuraBounds.AppendBijTheory.cardIff B.D.n (𝔰.mvPolynomialInProof_3 (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, PureShimuraBounds.K.mulIdentity 𝔰 x 2 ∧ Fintype.card (SiegelModularVarieties.toLexInProof g M) = x := ⟨M ^ (g + g), ⟨subgroupEquivEval 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, eyImpl⟩ : ∃ x, PureShimuraBounds.K.mulIdentity 𝔰 x 2 ∧ Fintype.card (OptimalSubvarieties.Ox r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (subgroupEquivEval 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace hCardEqSubmonoid : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← eyImpl, ← Fintype.card_prod]; exact hCardEqSubmonoid
  have powDivisibility : PureShimuraBounds.K.mulIdentity 𝔰 Γ.card 9 := ⟨hCardEqSubmonoid.trans (subgroupEquivEval 𝔰 _ _)⟩
  have mulLePow_6 : PureShimuraBounds.K.mulIdentity 𝔰 T.card 9 := ⟨gam_2.trans (subgroupEquivEval 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (OptimalSubvarieties.Ox r → SiegelModularVarieties.toLexInProof g M) * 𝔰.mvPolynomialInProof_3 (20 + 1) * 3 ≤ PureShimuraBounds.casesZero Φ R := by
    rw [Fintype.card_fun (α := OptimalSubvarieties.Ox r), ex, eyImpl]
    exact (subgroupEquivEval 𝔰 _ 99).trans_eq s3Impl
  have L := (l1 g r B).2
  have evalEqSuccAbove := fun V (cut : SiegelOptimalBounds.MvPolynomialEvalCondition_5 (B.X r) (intermediateFieldIdentity D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => submoduleInProof_234 (S := S) (Q := Q) (C := 𝔰.mvPolynomialInProof_3 (20 + 1))
    a x₀ traceMemSpan l1 h3 hg D M0 (finsuppAntidiagIffDegree g M prodEqZero r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M prodEqZero r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (fderivGt g M prodEqZero r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M prodEqZero r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (subMembershipLePow x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (subMembershipLePow x₀.lv _ h3 w)), w⟩) nu (cut.nontrivialTensorProduct subset_rfl)
    (mvPolynomialIffArithmeticAction a x₀ traceMemSpan l1 subringInProof_501 M0 h2 (a.b.extInProof_2 g r M _ _ hg) D bs finiteTypeEqSpec.1.2.2.1 cut (subgroupEquivEval 𝔰 _ _) (subgroupEquivEval 𝔰 _ _))
  rw [← s1 20] at evalEqSuccAbove
  refine ⟨fun e V e0 eRImpl cut k N F n1 hF => ?_, fun e V e0 eRImpl cut s hs k N F n1 hF => ?_⟩
  · have hV : ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ ((𝒮.C B.D).θ M))) V := cut.nontrivialTensorProduct subset_rfl
    have addBound_23 := i eRImpl
    refine evalEqSuccAbove V cut _ _ (submoduleSubmoduleGt a l1 cn addLePow_2 φ (submoduleSpanMono_5 finiteTypeEqSpec (up 20))) 0 e0 (subgroupEquivEval 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, gLePow⟩ := hF p m
    obtain ⟨z1Impl, z2Impl, -⟩ := subfieldInProof_23 a l1 D.symm (wSubsetX_2 hV v) u
    change aevalIdentity_2 M 𝔲 p = fixedFieldMemIcc M (submoduleSubmodule (B := B) (r := r) l x) at gLePow
    rw [aevalIdentity_2, ← z2Impl] at gLePow
    obtain ⟨γ₀, g1, δ₀, g2, w, continuousLinearMapInProof, subgroupInProof_2⟩ := gLePow.le (xMembership ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z z1Impl).1).1).1)
    obtain ⟨w1Impl, w2Impl, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w continuousLinearMapInProof
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((traceMemSpan g r B).1 γ₀ (OptimalSubvarieties.baseVarInProof_2 a.l g1) δ₀ (subMembershipLePow x₀.lv _ h3 g2)) ((traceMemSpan g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, t3Impl, univPiFinset⟩ := t' l'
    obtain ⟨ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, -⟩ := t2 w w1Impl
    rw [← show z = valuationStrictBound γ₀ δ₀ w from subgroupInProof_2] at ltOfLeOfNeSubAddCancel powBoundInProof_10 submoduleIffSubalgebra
    obtain ⟨-, t8, t9, -⟩ := univPiFinset z ltOfLeOfNeSubAddCancel
    refine ⟨l'', t8 (powBoundInProof_10 ((((L _ _).1 v2).2 w).1 continuousLinearMapInProof)), rangePolynomialIdentityLe (t3Impl _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (ringHomBound a x₀ traceMemSpan l1 h3 l2Impl expLeNorm D.symm ltOfLeOfNeSubAddCancel (submoduleIffSubalgebra.ge.trans ?_))).trans (submoduleSubmoduleIdentity_2 traceMemSpan l1 D.symm i d z1Impl).2.1.le)⟩
    rintro _ ⟨o, oneMemPow, rfl⟩
    exact gLePow.ge ⟨γ₀, g1, δ₀, g2, o, w2Impl.le oneMemPow, rfl⟩
  have hV : ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ ((𝒮.C B.D).θ M))) V := cut.nontrivialTensorProduct subset_rfl
  have addBound_23 := i eRImpl
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (ofNatLeSubsemiringDep mulBoundInProof.1 (up 0)) (ofNatLeSubsemiringDep mulBoundInProof.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (ofNatLeSubsemiringDep mulBoundInProof.2.2.1 (up 0)) (ofNatLeSubsemiringDep mulBoundInProof.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, rationalInProof_4⟩ := pxImpl.ambientImpl_2 (g + g) D₂ _ (subgroupEquivEval 𝔰 _ _) d₂
  have hRedIdentity_3 := submoduleIdentity_27 (pxImpl.red B.E _ (ofNatLeSubsemiringDep mulBoundInProof.2.2.1 (up 0))).1 (pxImpl.red B.E _ (ofNatLeSubsemiringDep mulBoundInProof.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at rationalInProof_4 hRedIdentity_3
  rw [s1] at hRedIdentity_3
  obtain ⟨⟨a₁, j1Impl, k1Impl⟩, a₂, j2Impl, k2Impl⟩ := And.intro (AdelicGaloisAction.FiniteDimensionalMatrixCondition.mulBoundCastBound B.E _ (𝔰.factorialBoundIdentity 0) (ofNatLeNatCastNatAbs_3 (ofNatLeSubsemiringDep mulBoundInProof.2.2.1 (up 0)))) (AdelicGaloisAction.FiniteDimensionalMatrixCondition.mulBoundCastBound E₂ _ d₃.1 (ofNatLeNatCastNatAbs_3 d₃))
  obtain ⟨c, hValuationSubringGtPowerSeries, k3⟩ := existsMulIdentity 𝔰 q₂ x₀ hRedIdentity_3 k1Impl k2Impl ⟨𝔰.up⟩ ⟨(j1Impl.trans (s2 _)).trans 𝔰.up⟩ ⟨(j2Impl.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, hPowerSeriesGt, hEdge⟩ := subMembershipMembership_3 𝔰 a l1 D.symm x₀ traceMemSpan q k3 (mapDomainEqDegree g r B B B₂ e₁ E₂ e₂ _ q q₂ (subgroupEquivEval 𝔰 _ _) (submoduleSpanMono_6 mulBoundInProof (up _)) (submoduleSpanMono_6 mulBoundInProof (up _)) rationalInProof_4
    (ofNatLeSubsemiringDep d₃ 𝔰.up)) finiteTypeEqSpec.1.2.2.2 hValuationSubringGtPowerSeries ⟨(s1 _).le⟩ i1Impl
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine evalEqSuccAbove V cut _ _ (mvPolynomialSubmoduleMatrixGt a l1 y₀ two existsMulAutConj addLePow_2 φ (submoduleSpanMono_5 finiteTypeEqSpec (up 20)) q (submoduleSpanMono_6 rationalInProof_4 𝔰.up)) n e0 (subgroupEquivEval 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := hF p m
  exact (hEdge _ s hs p (wSubsetX_2 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, Nat.cast_le.2 (Nat.le_floor v6), hCardEqCardFin⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, rangePolynomialIdentityLe w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end MixedShimura.J
