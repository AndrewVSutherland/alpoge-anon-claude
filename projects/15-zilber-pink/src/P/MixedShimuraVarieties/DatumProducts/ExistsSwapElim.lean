import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.DatumProducts.PaTgt
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open PureShimura PureShimura.AdelicGaloisAction SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2)
open PureShimuraBounds (IsAlgebraicSubringCondition submoduleCompletion)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {g M R n : ℕ}

theorem matrixIdentity_91 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) {c 𝒯 r} {𝔲 : OptimalSubvarieties.Sub r} (hg : OptimalSubvarieties.ValuationCondition g M c 𝒯) (maxLeMaxRightMap : 3 ∣ M) (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (B : SubmoduleFinAttributeCandData g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (SiegelModularVarieties.mvPolynomialInProof_7 M) = SiegelModularVarieties.mvPolynomialInProof_7 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (s3Impl : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', ClosedConditionDimCondition_2 (B.X r) (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', ClosedConditionDimCondition_2 (B.X r) (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).SrcTgtCoreConditionToRData σ (B.filterInProof_4 x) (B.filterInProof_4 x') u := by
  have M0 := hg.maxIdentity.1
  obtain ⟨boundedDegreePolynomial, -⟩ := (S.C B.D).base M M0 maxLeMaxRightMap
  obtain ⟨T, -, -, c1⟩ := a.b.conjInProof g r M M0 hg.overSpec σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 maxLeMaxRightMap s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := matrixMapMul_2 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := cDistinct_2 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.evalIffFilter h.2.1.1) (boundedDegreePolynomial.model.ne _ h.2.1.2)
    (mulNeZeroSmulSmul (invNeZeroSmulSmul c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, continuousLinearMapInProof, e'⟩ := (boundedDegreePolynomial.sep p c2.2.1 _ h.2.1.2).1 h2
  have nlImpl : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have mapDomainEqDegree : OptimalSubvarieties.rankLeMinpoly w = OptimalSubvarieties.rankLeMinpoly T := by
    rw [(((a.l.extInProof_3 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6]
  obtain ⟨v, m1, c3Impl⟩ := existsIsIntegralCoreCondition a.G hg maxLeMaxRightMap s1 (τ := OptimalSubvarieties.rankLeMinpoly x.1) (τ' := OptimalSubvarieties.rankLeMinpoly x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine mulNeZeroSmulSmul (y := SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T)) ?_ ?_
    · rw [nlImpl _ hx.1, nlImpl _ c1.2.1]; exact mulDivCancelMatrixGt _ c1.2.2
    · rw [← mapDomainEqDegree, nlImpl _ g2.1, nlImpl _ h.2.1.1, e]; exact mulDivCancelMatrixGt _ ((((a.b.extInProof_2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentiableExpSubmoduleDimData, t1, t2⟩ := y.uniformPoints_3 g _ _ _ B.singleIdentity_6
  obtain ⟨u1, prodEqMul, -⟩ := t2 σ _ _ v m1 c3Impl
  obtain ⟨z', primrecGtUnpair, modelInProof, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl s3Impl).1 (B.filterInProof_4 x) (filterMembership hx)
  have sizeInProof := ((y.m0 _ (linExpSym (S.C B.D)) σ _ _ u m).2.2.1 δ (subMembershipLePow maxLeMaxRightMap continuousLinearMapInProof)).1
  rw [← e'] at sizeInProof
  exact inlMemInr y B.prodIdentity_2 (P := linExpSym (S.C B.E)) (y.psImpl g _ _ _ B.singleIdentity_6 DifferentiableExpSubmoduleDimData t1 _ _) (y.pc _ _ _ (S.C B.D)) prodEqMul sizeInProof modelInProof
theorem subringInProof_30 (h : MixedSiegelBounds.subringInProof n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound n (g + 65536)))).trans h.2
theorem mvPolynomialInProof_694 (h : 0 < M) : IsAlgebraicSubringCondition (2 * M ^ 2) (SiegelModularVarieties.mvPolynomialInProof_7 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, SiegelModularVarieties.mvPolynomialInProof_7, SiegelModularVarieties.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (grImpl : submoduleCompletion F) (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S)
include grImpl nm
theorem mvPolynomialInProof_506 (lv : MixedSiegelBounds.subringInProof n g M) {i : toLexInProof g M} (h : MixedShimuraBounds.repEqTop i R) :
    ∀ z ∈ ({SiegelModularVarieties.mvPolynomialInProof_7 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), IsAlgebraicSubringCondition (F R) z := by
  have b := h.2.1.1
  have l := (SiegelOptimalBounds.rBound 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact MixedShimuraBounds.impOfNatLe_2 (mvPolynomialInProof_694 lv.1) ((PureShimuraBounds.ValInvImpTheory.evalGtIdentity b (PureShimuraBounds.ValInvImpTheory.coeffEqSupport b (by decide)) (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule (j := 7) b (PureShimuraBounds.ValInvImpTheory.powIdentity_2 l)
      (PureShimuraBounds.ValInvImpTheory.coeffEqSupport b (by decide)))).trans (grImpl.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, subringInProof_30 lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem mvPolynomialMatrixIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) : MixedShimuraBounds.SubringFilterCondition F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := valuationLtOne g M lv
  have k := fun z u => s z (mvPolynomialInProof_506 grImpl nm lv h z u)
  exact (matrixIdentity_91 a y hg (subringInProof_30 lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem casesZero_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) : MixedShimuraBounds.SubringFilterCondition (PureShimuraBounds.casesZero F) S := fun g M lv i f R h σ s =>
  mvPolynomialMatrixIdentity grImpl nm a y valuationLtOne g M lv i f R h σ fun z u => s z (MixedShimuraBounds.impOfNatLe_2 u (MixedShimuraBounds.powBoundInProof_28 (m := 1) (n := 99) grImpl (by norm_num) R))
theorem existsSwapElim (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (cjImpl : LieValuationPrimesCondition_2) (l1 : LieMinpolyIdentityCondition) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition n) (al : ModSpecTheory.MatrixOptCondition n)
    (lv : MixedSiegelBounds.subringInProof n g M) {i : toLexInProof g M} (f : AddSubgroupDiffDifferentiableData S i) : ∃ f' : AddSubgroupDiffDifferentiableData S i, ∀ R, MixedShimuraBounds.repEqTop i R → IsAlgebraicSubringCondition (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, MixedShimuraBounds.repEqTop i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, z1Impl, z2Impl, -, powMemAddSubmonoid, -⟩ := fl _ _ (h.2.1.1.trans (MixedShimuraBounds.rStrictBound grImpl _).le) (mvPolynomialInProof_506 grImpl nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (z2Impl.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => MixedShimuraBounds.impOfNatLe_2 z1Impl (((MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) _).trans (grImpl.le _)).trans
      (grImpl.mono (grImpl.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({SiegelModularVarieties.mvPolynomialInProof_7 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := powMemAddSubmonoid z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := valuationLtOne g M lv
  have maxLeMaxRightMap := subringInProof_30 lv
  replace al := al g M lv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ ((S.C B.D).base M lv.1 maxLeMaxRightMap).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, SubmoduleFinAttributeCandData.IntegralIdentityLogCondition l p → SubmoduleFinAttributeCandData.SubSubmoduleCondition l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.conjInProof g r M lv.1 hg.overSpec σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 maxLeMaxRightMap (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := matrixMapMul_2 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (matrixIdentity_91 a y hg maxLeMaxRightMap 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have k1Impl := (L1 p hp).2.2.2
  have k2Impl := (L1 _ c0.2.1).2.2.2
  rw [(a.b.conjInProof_29 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (cjImpl S B.E σ _ _ w n).1, ← k1Impl] at k2Impl
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel k2Impl).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end MixedShimura.MatrixSpanBoundCondition
