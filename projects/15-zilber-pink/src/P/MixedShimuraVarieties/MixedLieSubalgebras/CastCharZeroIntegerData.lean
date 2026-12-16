import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.RedL
import P.MixedShimuraVarieties.MixedLieSubalgebras.AddMem

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Matrix Metric MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData MvPolynomialMetricCondition)
open OptimalSubvarieties (detNeAlgebraMap baseVarInProof)
open OptimalSubvarieties.N (wSubsetX_2 ackMembershipMembership invNeZeroSmulSmul)
open SiegelOptimalBounds (SubfieldWittVectorCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type}
def subringInProof_71 (d : ℕ) (p : B.P r) : Prop := MixedSiegelBounds.MorGtSubringCondition p.1 ∧ PureShimuraBounds.mvPowerSeries B.D d p.2
theorem subringInProof_71.zModIff {d} {p : B.P r} (h : subringInProof_71 d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def CastCharZeroIntegerData (Θ : B.P r → κ → ℂ) (𝔲 : OptimalSubvarieties.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, SubfieldWittVectorCondition Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, subringInProof_71 d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ minpolyIdentity (lieInProof_2 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)
theorem residueEqZero {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (hMap_4 : 1 ≤ Y) (hNLeY : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) {Φ : ℕ → ℕ} {𝒮 : EvenAevalIdentityValuationData} {𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲} {d : ℕ}
include a l1
theorem submoduleSubmoduleGt (h : MixedShimuraBounds.BinaryPolynomialTopCondition_2 Φ 𝒮) (lv : MixedSiegelBounds.subringInProof 6 g M) (φ : AddSubgroupDiffDifferentiableData 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (finiteTypeEqSpec : MixedShimuraBounds.repEqTop ⟨r, 𝔲, 𝒟, B⟩ d) : CastCharZeroIntegerData (intermediateFieldIdentity (OptimalSubvarieties.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, IntegralIdentityLogCondition l p ∧ TotalDegreeCondition l N ∧ submoduleSubmodule l p ⊆ submoduleSubmodule (lieInProof_2 𝔲 p) p) d (Φ d) := fun e β f e0 mvPolynomialInProof_20 hf _ k N F n1 hF hc => by
  have subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 := 𝒟.symm
  choose! l b1Impl b2Impl b3Impl using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, primrecGtUnpair, wittVector⟩ := h g M lv _ φ d finiteTypeEqSpec e β N F l f e0 mvPolynomialInProof_20 n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, b1Impl p m, b2Impl p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ submoduleSubmodule (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨n2Impl, toNNRealSubmodule, -⟩ := ((L _ _).2 ((L _ _).1 (b1Impl p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, primrecGtUnpair, fun k v w => tendstoBound_5 (wittVector k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, gLePow⟩ := And.intro (submoduleSubmoduleIdentity_4 a v n2Impl) (submoduleSubmoduleIdentity_4 a v ((L _ _).1 ((l1 g r B).1 𝔲 subIsSymm _ (hF _ m).1.zModIff).1).1)
  refine minpolyIdentityBound_4 l1 v1 v3 ?_
  rw [v2, gLePow, toNNRealSubmodule, ← statement_eq_proof_type a l1 subIsSymm (hF _ m').1.zModIff (b3Impl p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (b3Impl p' m')
theorem mvPolynomialSubmoduleMatrixGt (y₀ : SubgroupZModSpanIdentityDerivation) (two : MeasurableSpaceMeasureCondition) (h : MixedShimuraBounds.SubringSubgroupZModCondition Φ 𝒮) (lv : MixedSiegelBounds.subringInProof 6 g M) (φ : AddSubgroupDiffDifferentiableData 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (finiteTypeEqSpec : MixedShimuraBounds.repEqTop ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) (mulBoundInProof : MixedShimuraBounds.genSubgroupEquiv B₂ d) : CastCharZeroIntegerData (intermediateFieldIdentity (OptimalSubvarieties.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // subringInProof_71 d s} => SubmoduleSubmoduleLieCondition_3 e 𝔲 s.1) d (Φ d) := fun n β f e0 mvPolynomialInProof_20 hf ⟨s, hs⟩ _ N F submoduleMatrix hF hc => by
  have subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨mapDomainEqDegree, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l b1Impl b2Impl b3Impl using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, x2Impl, wittVector⟩ := h g M lv _ φ d finiteTypeEqSpec B₂ e s q mulBoundInProof hs.1 hs.2 n β N F l f e0 mvPolynomialInProof_20 submoduleMatrix hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, b1Impl p m, b2Impl p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change jjImpl e s (x 0) ∈ submoduleSubmodule (l p') (jjImpl e s p') at u
  refine ⟨x, x1, m, x2Impl, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (b1Impl p' m')).2 _).1 u
  obtain ⟨n2Impl, toNNRealSubmodule⟩ := (L _ _).1 ad
  obtain ⟨v3, gLePow⟩ := submoduleSubmoduleIdentity_4 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 subIsSymm _ (hF _ m).1.zModIff).1).1
  obtain ⟨⟨k₂, k1Impl, k2Impl, -⟩, k₃, k3, k4, k5⟩ := And.intro (mapDomainEqDegree s hs.zModIff k _ v) (mapDomainEqDegree s hs.zModIff _ _ v3)
  obtain ⟨v1, v2⟩ := submoduleSubmoduleIdentity_4 a k1Impl n2Impl
  refine tendstoBound_5 (wittVector k₂ k1Impl fun t o => k2Impl.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((minpolyIdentityBound_4 l1 v1 k3 ?_).trans k5.le) 1)
  rw [v2, k2Impl, k4, gLePow, ← statement_eq_proof_type a l1 subIsSymm (hF _ m').1.zModIff (b3Impl p' m' _ (hF _ m).1.zModIff ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, oneMemPow, rfl⟩, powBoundInProof⟩
  exact ⟨o, ⟨oneMemPow, b3Impl p' m' o ((((l1 g r B).2 _ _).2 v).2.1 oneMemPow) ((toNNRealSubmodule _).1 powBoundInProof)⟩, rfl⟩
include x₀ traceMemSpan
theorem submoduleInProof_234 (h3 : 3 ∣ M) {c₀ 𝒯} (hg : OptimalSubvarieties.ValuationCondition g M c₀ 𝒯) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (finsuppAntidiagIffDegree : ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (Θ x) (Θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) x))
    (morSubalgebraEndGt : ∀ p ∈ B.X r, dim (B.X r) (isHomogeneousIdentity Θ) (aevalIdentity_2 M 𝔲 p) + Module.finrank ℚ 𝔲 = minpolyIdentity (lieInProof_2 𝔲 p) p)
    (co : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, SubInfinitePlaceBasicTagCases (B.X r) (isHomogeneousIdentity Θ) fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x)
    (ju : ∀ V (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (x : ℂ → B.P r), ClosedImpl (B.X r) (isHomogeneousIdentity Θ) V → MetricBallCondition x → (x 0).1 ∈ Z.idealMvPowerSeries →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) →
        MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)) → ClosedConditionDimCondition (B.X r) Θ (aevalIdentity_2 M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, subringInProof_71 d (valuationStrictBound γ δ z)) {Γ : Finset (SiegelModularVarieties.submoduleAddSubmonoid (g + r))}
    (hΓ : ∀ γ, baseVarInProof γ → ∃ γ' ∈ Γ, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) {T : Finset (memPts B.D.n)}
    (t2 : ∀ δ ∈ B.D.subMembership 3, ∃ δ' ∈ T, δ' ∈ B.D.subMembership 3 ∧ δ'⁻¹ * δ ∈ B.D.subMembership M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (OptimalSubvarieties.Ox r → SiegelModularVarieties.toLexInProof g M) * C * 3 ≤ ω) {V} (hV : ClosedImpl (B.X r) (isHomogeneousIdentity Θ) V)
    (mvPolynomialAddBound : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, ∀ Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, SubfieldWittVectorCondition Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ valuationStrictBound γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : CastCharZeroIntegerData η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (hMap_4 : 1 ≤ Y) (hNLeY : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (isHomogeneousIdentity Θ) (aevalIdentity_2 M 𝔲 p) = k ∧
      ∀ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, Q s ((N + 2) ^ (e + 1)) (valuationStrictBound γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, ClosedConditionDimCondition (B.X r) Θ (aevalIdentity_2 M 𝔲) V p := by
  classical
  have submoduleInProof_8 := a.b.extInProof_2 g r M c₀ 𝒯 hg
  have tr : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, ∀ W, ClosedImpl (B.X r) (isHomogeneousIdentity Θ) W → ClosedImpl (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W) ∧
      (Subvariety (B.X r) (isHomogeneousIdentity Θ) W → Subvariety (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W)) ∧
        dim (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W) = dim (B.X r) (isHomogeneousIdentity Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.conjInProof_25 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show evalDistinct (fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x) W = valuationStrictBound γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (wSubsetX_2 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => submoduleSubmoduleIdentity_2 (γ := γ) (δ := δ) (x := x) (B := B) traceMemSpan l1 D.symm i d h
  have s2 := (a.b.conjInProof_11 g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ y1Impl y2 using OptimalSubvarieties.C.tMembership_3 (g := g) (M := M) D.symm
  choose Z hRLeY hZImpl using fun (γ : Γ.filter baseVarInProof) (o : OptimalSubvarieties.Ox r → SiegelModularVarieties.toLexInProof g M) => OptimalSubvarieties.hFMembershipIdentity.degreeMemSubgroup a.G a.l (OptimalSubvarieties.hFMembershipIdentity.basicInProof a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1) submoduleInProof_8 (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, finiteIndexInProof_14⟩, F', u1, primrecGtUnpair, wittVector⟩ := OptimalSubvarieties.N.logPos_2 (β := (Γ.filter baseVarInProof × T.filter (· ∈ B.D.subMembership 3)) × (OptimalSubvarieties.Ox r → SiegelModularVarieties.toLexInProof g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      IdealIndRenameBindData (Θ p) (Θ q) ∧ minpolyIdentity (lieInProof_2 𝔲 q) q = minpolyIdentity (lieInProof_2 𝔲 p) p ∧ (valuationStrictBound i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).idealMvPowerSeries ∩ (Z i.1.1 i.2).Z ∧
        subringInProof_71 d (valuationStrictBound i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (valuationStrictBound i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := wSubsetX_2 hV a1
    choose o ho using (submoduleInProof_8.off _ m.1).2
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, z1Impl, z2Impl⟩ : ∃ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.extInProof_3 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (b4Impl.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => AdelicGaloisAction.degreeOfEqMinpoly B.e (B.π τ) p.2)
        (by ext i j; simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6])) (TorCondition.yMemSubmoduleSubmodule (filterMembership m))⟩, (b4Impl.self_of_nhdsWithin m.1).2⟩
    obtain ⟨powMemAddSubmonoid, -, finCasesExacts⟩ := subfieldInProof_23 a l1 D.symm m z1Impl
    obtain ⟨γ, g1, δ, g2, continuousLinearMapInProof⟩ := red z powMemAddSubmonoid
    obtain ⟨⟨γ', subgroupInProof_2, decayLog, liftExistsNatGe⟩, δ', impLieMem, subDep_3, finrankPosTransLe⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨q1Impl, -, q2Impl⟩ := mm _ (OptimalSubvarieties.baseVarInProof_2 a.l liftExistsNatGe) _ (subMembershipLePow x₀.lv _ h3 finrankPosTransLe) z powMemAddSubmonoid
    have q3Impl := hZImpl ⟨γ', Finset.mem_filter.2 ⟨subgroupInProof_2, decayLog⟩⟩ o _ liftExistsNatGe _ ⟨b3Impl z1Impl.1, z2Impl⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨subgroupInProof_2, decayLog⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨impLieMem, subDep_3⟩⟩), o), _, q1Impl, (finsuppAntidiagIffDegree p m _ q1Impl).2 ⟨_, liftExistsNatGe, _, finrankPosTransLe, z, z1Impl, rfl⟩, q2Impl.trans finCasesExacts, ?_⟩
    rw [← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l liftExistsNatGe) decayLog _ _ powMemAddSubmonoid]
    refine ⟨q3Impl, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨continuousLinearMapInProof, a3 z z1Impl γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (residueEqZero n0 hMap_4 hNLeY) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q q1Impl q2Impl q3Impl q4Impl q5 q6 using primrecGtUnpair
  obtain ⟨i1Impl, i2Impl⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have idealSpan := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := mvPolynomialAddBound _ i1Impl _ i2Impl (Z γ₀ finiteIndexInProof_14) fun i => (hRLeY _ _ i).trans (by rw [y1Impl, mul_one])
  obtain ⟨x, v1, v2, v3, gLePow⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => valuationStrictBound γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨q5 p m,
      (f2 _ (q5 p m).zModIff).2 ⟨⟨_, ackMembershipMembership hV (idealSpan p m).1 (q1Impl p m) (q2Impl p m), rfl⟩, (q4Impl p m).2⟩,
      by rw [(mm _ i1Impl _ i2Impl _ (q1Impl p m)).2.2, q3Impl p m, ← morSubalgebraEndGt p (wSubsetX_2 hV (idealSpan p m).1), (idealSpan p m).2.1], q6 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, b0Impl, b1Impl⟩ := q2Impl p hp
        obtain ⟨b', b2Impl, b3Impl⟩ := invNeZeroSmulSmul (q2Impl p' hp')
        rw [← subringEqNorm a i1Impl δ₀.1 (q1Impl p' hp'), ← show _ = valuationStrictBound _ _ (q p') from e, subringEqNorm a i1Impl _ (q1Impl p hp), b1Impl, smul_smul] at b3Impl
        exact ⟨_, mul_ne_zero b2Impl b0Impl, b3Impl⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ i1Impl _ i2Impl V hV).1
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := ju _ (Z γ₀ finiteIndexInProof_14) x c1 v1 (e0 ▸ (q4Impl p m).1) (fun t o => (f2 _ (ballInProof_3 v1 t o)).1 (v3 t o)) gLePow
  obtain ⟨-, b1Impl, b2Impl⟩ := tr _ (OptimalSubvarieties.baseVarInProof_3 a.l i1Impl) _ (inv_mem i2Impl) W w1Impl.1
  have pm := wSubsetX_2 hV (idealSpan p m).1
  refine ⟨p, u1 m, _, b1Impl w1Impl, ackMembershipMembership (b1Impl w1Impl).1 ⟨_, w2Impl, e0 ▸ subringEqNorm a i1Impl _ (q1Impl p m)⟩ pm (invNeZeroSmulSmul (q2Impl p m)),
    Set.image_subset_iff.2 fun z o => (submoduleExpSym o).elim fun z' h => ?_, submoduleInProof_20.trans b2Impl.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, subringEqNorm a i1Impl _ (wSubsetX_2 hV h.1)]
    exact h.1
  · obtain ⟨b3Impl, -, b4Impl⟩ := mm _ (OptimalSubvarieties.baseVarInProof_3 a.l i1Impl) _ (inv_mem i2Impl) z (wSubsetX_2 w1Impl.1 o)
    have pointSubmoduleLePow := (mm _ i1Impl _ i2Impl _ (q1Impl p m)).2.2
    rw [e0] at pointSubmoduleLePow
    have := And.intro (And.intro (morSubalgebraEndGt _ b3Impl) (morSubalgebraEndGt z (wSubsetX_2 w1Impl.1 o))) (And.intro (And.intro (morSubalgebraEndGt p pm) (morSubalgebraEndGt _ (wSubsetX_2 w1Impl.1 w2Impl)))
      (And.intro (hValuationEqMax z o) (q3Impl p m)))
    omega
end MixedShimura.J
