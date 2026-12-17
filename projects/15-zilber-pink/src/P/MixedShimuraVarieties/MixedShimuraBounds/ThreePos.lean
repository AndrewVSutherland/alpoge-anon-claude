import P.PureShimuraBounds.ZariskiClosureBounds.PowGt
import P.MixedShimuraVarieties.DatumProducts.ExistsSwapElim
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace3
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem OptimalSubvarieties.PolynomialBounds.addIdentity_507 (l : OptimalSubvarieties.submoduleFrame) {g r R : ℕ} (hB : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : SiegelModularVarieties.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ OptimalSubvarieties.LowLieCondition A)
    {N : ℕ} (n : SiegelOptimalBounds.E 9 R ≤ N) : OptimalSubvarieties.TotalDegreeCondition 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := existsValuationSubring_2 l.extInProof_7 _ (subalgebraInProof_51 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact oneMulVecSubmodule (wordInProof this (le_trans (SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 hB (pf.val SiegelOptimalBounds.Le.ackBound).mono)) n))
namespace MixedShimuraBounds.EqFalseIffHqTheory
open PureShimura MixedShimura MixedShimura.MatrixSpanBoundCondition MixedShimura.SubmoduleFinAttributeCandData Matrix
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimuraBounds (ContainsSpecialLinearImpl submoduleCompletion ElimCardValuationSubringCondition mvPowerSeries_3 casesZero)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem ofNatLeSubringMono {D : Dt} {R R' : ℕ} (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (h.2.2 j) l⟩
theorem arithmeticActionInProof_2 (x : LieCanonicalHeightsAddBoundGraphData) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {M : ℕ} (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.subMembership M) :
    IdealIndRenameBindData (C.θ M y) (C.θ M (arithmeticAction γ y)) :=
  ((C.base M m0 maxLeMaxRightMap).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem factorialBoundSubring_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (fa : ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ i : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S i)) (grImpl : submoduleCompletion F)
    (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S) (pd : SubgroupZModSubringCondition F) (ht : SubringSubmoduleSubmoduleCondition F S) : SubsemiringDepSubmoduleCondition F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨finiteTypeEqSpec, sD, modularFormEta, toNNRealInProof, subalgebraInProof_270⟩
  obtain ⟨b, hg, hr, hM⟩ := MixedSiegelBounds.repEqTop.factorialBound lv finiteTypeEqSpec.1
  have m0 := lv.1
  have maxLeMaxRightMap := subringInProof_30 lv
  have l1 := (rStrictBound grImpl R).le
  have l2Impl := (rStrictBound grImpl (F R)).le
  obtain ⟨_, _, go⟩ := valuationLtOne g M lv
  have submoduleInProof_8 := a.b.extInProof_2 g r M _ _ go
  obtain ⟨E', e', h', hToNNRealIdentity_2⟩ := pd _ _ R modularFormEta toNNRealInProof
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := wittVector_3 B.prodIdentity_2 h'
  obtain ⟨α, a1, a2, a3⟩ := subalgebraIdentity_16 B.prodIdentity_2
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.coefficientNormInProof_4 g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.extInProof_8 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').filterInProof_4 (p.1, B.filterInProof_4 p) ∈ submoduleInProof_2 U := fun p => (wittVector _ _ _).2 rfl
  have i1Impl : ∀ p ∈ B.X r, (B.up h').filterInProof_4 (p.1, B.filterInProof_4 p) ∈ E'.X := fun p u => filterMembership (B := B.up h') (p := (p.1, B.filterInProof_4 p)) ⟨u.1, filterMembership u⟩
  have W : ∀ z, z ∈ submoduleSubmodule (B := B.up h') (𝔭, U) (o.1, B.filterInProof_4 o) ↔ ∃ p ∈ B.X r, z = (p.1, B.filterInProof_4 p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨k1Impl, k2Impl, k3⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := AdelicGaloisAction.ShimuraDatumOperations.uIdentity_2 (e := B.e) z
      obtain rfl : B.π (OptimalSubvarieties.rankLeMinpoly T) = c := (wittVector _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 k3)
      exact ⟨(T, d), ⟨k1Impl.1, ((B.prodIdentity_2.2.1 _ _).1 ((h'.2.1 _ _).1 k2Impl).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, i1Impl p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨finiteTypeEqSpec.1.1.trans l1, finiteTypeEqSpec.1.2.trans l1⟩, finiteTypeEqSpec.2.1.trans l1, fun i => (finiteTypeEqSpec.2.2.1 i).trans l1,
    OptimalSubvarieties.PolynomialBounds.wordInProof finiteTypeEqSpec.2.2.2 l1⟩, ofNatLeSubringMono toNNRealInProof l1, ofNatLeSubringMono modularFormEta l1, hToNNRealIdentity_2, fun i j k => PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (subalgebraInProof_270 i j k) l1⟩ (𝔭, U) (o.1, B.filterInProof_4 o)
    ⟨(hp' _ m.1).1, i1Impl o m, u1, i0 o⟩ ⟨OptimalSubvarieties.PolynomialBounds.addIdentity_507 a.l b hg hr hp (ackBoundPowBound grImpl (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), primrecGtUnpair⟩
  have valuationInProof_88 : PureShimuraBounds.subringInProof M R := ⟨m0, maxLeMaxRightMap, hM⟩
  have v3 : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, PureShimuraBounds.MvPolynomialMatrixCondition ℝ R (0 : MatrixMvPolynomialCondition n ℝ) := fun _ _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) b)
  have G := nm.grImpl _ _ α 0 M M R toNNRealInProof sD valuationInProof_88 valuationInProof_88 (a2 R b) (z0 _) a1
  have G' := nm.grImpl _ _ 1 0 M 3 R toNNRealInProof toNNRealInProof valuationInProof_88 v3 (fun i j => by rw [one_apply]; exact leTransExacts b _) (z0 _)
    (algebraicIndependentIff_2 (fun x => by simp) fun y u => (normLeDeriv y).symm ▸ u)
  have c : ∀ {D N}, mvPowerSeries_3 D R → PureShimuraBounds.subringInProof N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans l2Impl)
  have K := mulEqSupport_4 grImpl (b.trans (l1.trans l2Impl)) ((MixedSiegelBounds.R.cardBound_29 b hg hr hM).trans ((ackBoundPowBound grImpl (m := 0) b le_rfl).trans l2Impl))
    ((Fintype.card_fin _).trans_le (finiteTypeEqSpec.2.1.trans (l1.trans l2Impl))) (c sD valuationInProof_88) (c toNNRealInProof v3) (c toNNRealInProof valuationInProof_88) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((finiteTypeEqSpec.2.2.1 i).trans (l1.trans l2Impl))) H (PureShimuraBounds.K.P.eqvAddSubmonoid G l2Impl) (PureShimuraBounds.K.P.eqvAddSubmonoid G' l2Impl)
  refine (congrArg (ElimCardValuationSubringCondition _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, prodEqMul, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (submoduleInProof_8.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 maxLeMaxRightMap).1
    obtain ⟨p1, p2⟩ := cDistinct_2 (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (filterMembership n))
      (invNeZeroSmulSmul (mulNeZeroSmulSmul (matrixInProof_506 (((submoduleInProof_8.mem γ).1 g1).2 _ n.1) (arithmeticActionInProof_2 x (S.C B.E) m0 maxLeMaxRightMap (filterMembership n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (filterMembership n) _ m1).1 (invNeZeroSmulSmul (mulNeZeroSmulSmul ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (filterMembership n) _ prodEqMul).1 (invNeZeroSmulSmul (mulNeZeroSmulSmul ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, mulLePow⟩ := ((y.lp _ _ _ _ B.prodIdentity_2).1 M δ₁ maxLeMaxRightMap).1 d1
    obtain ⟨N, hN⟩ := degreeEqN 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (matrixInProof_4 α *ᵥ arithmeticAction δ₁ (AdelicGaloisAction.degreeOfEqMinpoly B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (matrixInProof_4 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [AdelicGaloisAction.ShimuraDatumOperations.arithmeticActionIdentity_36 mulLePow, a3] at e1
    rw [normLeDeriv] at e2
    refine ⟨p, n, ?_, mulNeZeroSmulSmul (arithmeticActionInProof_2 x _ three_pos dvd_rfl (filterMembership n) (AdelicGaloisAction.subMembershipLePow maxLeMaxRightMap d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = matrixInProof_26 (OptimalSubvarieties.optionEquivLeftEqZero 𝒟.α u) w from funext e]
    exact matrixInProof_506 (powNeZeroDegreeIdentity hN (invNeZeroSmulSmul p1)) (mulNeZeroSmulSmul (arithmeticActionInProof_2 x _ m0 maxLeMaxRightMap n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨OptimalSubvarieties.co M p.1, (S.C B.E).θ M (B.filterInProof_4 p), s • (S.C B.D).θ M p.2, ⟨_, MatrixSpanBoundCondition.xMembership ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, filterMembership n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, filterMembership n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (normLeDeriv _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem factorialBoundCut (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (al : ModSpecTheory.MatrixOptCondition 8)
    (fa : ∀ S, ContainsSpecialLinearCondition S → ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ i : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S i)) :
    RelationTransGenCondition (fun F S => SubgroupZModSubringCondition F ∧ SubringSubmoduleSubmoduleCondition F S) fun F S => SubsemiringDepSubmoduleCondition F S ∧ ForAllDataIdealCondition F S := fun F S p h => by
  have grImpl := p.grImpl.tosubmoduleCompletion
  have L := factorialBoundSubring_3 a x y valuationLtOne (fa S p.evalMemMul) grImpl p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => PureShimuraBounds.K.P.eqvAddSubmonoid (L g M lv i f R k) (powBoundInProof_28 grImpl (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : MixedSiegelBounds.subringInProof 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.evalMemMul g M lv i
  obtain ⟨f, hf⟩ := existsSwapElim grImpl p.nm a y y.conj l1 PureShimuraBounds.K.ForAllDataInProof.detIdentity_2 valuationLtOne al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := MixedSiegelBounds.repEqTop.factorialBound lv k.1.1
  have l := (rStrictBound grImpl R).le
  have c : Fintype.card f.aevalIdentity_2.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, subringInProof_30 lv, hM⟩).r) ((monotoneIterateOfIdLeLtAckRightLe_2 (by decide) _).trans (grImpl.le _)))
  have u := powBoundInProof_28 grImpl (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, impOfNatLe_2 (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), PureShimuraBounds.K.P.eqvAddSubmonoid ?_ (powBoundInProof_28 grImpl (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (ElimCardValuationSubringCondition _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (powGt_54 grImpl (b.trans (powBoundInProof_28 grImpl (m := 0) (by norm_num) R)) (c.trans (powBoundInProof_28 grImpl (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (powBoundInProof_28 grImpl (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem threePos (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (al : ModSpecTheory.MatrixOptCondition 8)
    (fa : ∀ S, ContainsSpecialLinearCondition S → ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ i : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S i)) (pd : ∀ F, submoduleCompletion F → SubgroupZModSubringCondition F) : CasesZeroCondition :=
  fun F S p h => factorialBoundCut a x y l1 valuationLtOne al fa F S p ⟨pd F p.grImpl.tosubmoduleCompletion, h⟩
end MixedShimuraBounds.EqFalseIffHqTheory
