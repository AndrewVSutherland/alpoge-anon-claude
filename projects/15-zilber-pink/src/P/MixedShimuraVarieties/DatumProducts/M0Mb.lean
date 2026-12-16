import P.MixedShimuraVarieties.DatumProducts.Chart
import P.MixedShimuraVarieties.DatumProducts.UpdateIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.MulMembershipSumEqZero
import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAntiMonoZeroLocus

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set Function PureShimura PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.T MixedShimura.M PureShimuraBounds.U
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity SubInfinitePlaceBasicTagCases totalDegreeEqAeval)
open OptimalSubvarieties (co detEqUniv baseVarInProof OffMonoBaseVarTData)
open MixedShimura.NumberFieldLogHeightCondition_2 (invNeZeroSmulSmul mulNeZeroSmulSmul invNeZeroDivEqInvMul parNeZero)

variable {g r j M M' : ℕ} {B : SubmoduleFinAttributeCandData g} {B' : SubmoduleFinAttributeCandData (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {θ' : MatrixMvPolynomialCondition B'.D.n ℝ → κ' → ℂ}
abbrev pXImpl (B : SubmoduleFinAttributeCandData g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev idealMvPolynomial_4 (p : Fin j → B.P r) (c : Fin j → OptimalSubvarieties.elimAddCases g r M × κ) : ℂ := ∏ i, intermediateFieldIdentity (co M) θ (p i) (c i)
theorem prodNeZeroIffMemUniv {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : IdealIndRenameBindData (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : IdealIndRenameBindData (φ (p i)) (φ (q i)) :=
  have n' := parNeZero h n
  invNeZeroDivEqInvMul (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (updateIdentity_19 n' i t).symm.trans ((OptimalSubvarieties.C.invNeZeroDivEqInvMul_2 h c _).symm.trans (updateIdentity_19 n i t)))
theorem continuousInProof_55 : Continuous (fromBlocksIdentity (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => PureShimuraBounds.U.fromBlocksIdentity e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((continuousMatrix_4 j).comp u).prodMk v
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (finrankEqSubmodule : PureShimuraBounds.U.submoduleInProof_12 e) (L : matrixInProof_25 B r M θ) (L' : matrixInProof_25 B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem gMemIdeal : ∃ 𝒯, SiegelModularVarieties.F.ModelInProof (pXImpl B r j) (idealMvPolynomial_4 M θ) 𝒯 :=
  MapBindKerTheory.cardIdentity L.mod.choose_spec (Y := pXImpl B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem iffSepNeIff (u : p ∈ pXImpl B r j) (v : q ∈ pXImpl B r j) : IdealIndRenameBindData (idealMvPolynomial_4 M θ p) (idealMvPolynomial_4 M θ q) ↔ ∀ i, q i ∈ fixedFieldMemIcc M {p i} := by
  refine ⟨fun h i => ?_, fun h => MapBindKerTheory.evalIffAeval (u := fun i => intermediateFieldIdentity (co M) θ (p i)) (v := fun i => intermediateFieldIdentity (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((gMemIdeal L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (prodNeZeroIffMemUniv n h i)
include a
include finrankEqSubmodule in
theorem zModIff : MapsTo (fromBlocksIdentity e) (pXImpl B r j) (B'.X (r * j)) :=
  fun _ u => ⟨OptimalSubvarieties.matrixInProof_45.mulMembership_4 j _ fun i => (u i trivial).1, (finrankEqSubmodule.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem subringIdentity {p q : B.P r} (u : p ∈ B.X r) : q ∈ fixedFieldMemIcc M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact subsemiringDepMemOfEqOfMemMem a x (OptimalSubvarieties.baseVarInProof_2 a.l v) w u
include L in
theorem e2 (W) : totalDegreeIffEval e M W = mulIdentity_9 (pXImpl B r j) (idealMvPolynomial_4 M θ) (fromBlocksIdentity e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ pXImpl B r j := fun i _ => subringIdentity a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (iffSepNeIff L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (iffSepNeIff L u o).1 v i⟩, w⟩⟩
include L in
theorem mvPolynomialIffAeval (u : p ∈ pXImpl B r j) {c} (n : idealMvPolynomial_4 M θ p c ≠ 0) : ∃ K ⊆ pXImpl B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (totalDegreeEqAeval (idealMvPolynomial_4 M θ) c p),
    ∀ z ∈ pXImpl B r j, idealMvPolynomial_4 M θ z c ≠ 0 → totalDegreeEqAeval (idealMvPolynomial_4 M θ) c z = u → ∃ q ∈ K, IdealIndRenameBindData (idealMvPolynomial_4 M θ q) (idealMvPolynomial_4 M θ z) := by
  obtain ⟨m0, maxLeMaxRightMap, ⟨_, _, valuationLtOne⟩, _, b⟩ := L.subMembership
  have submoduleInProof_8 := a.b.extInProof_2 g r M _ _ valuationLtOne
  choose K k1Impl k2Impl k3 using fun i => MixedShimura.NumberFieldLogHeightCondition_2.mvPolynomialIffAeval x submoduleInProof_8 b m0 maxLeMaxRightMap (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => k1Impl i, isCompact_univ_pi k2Impl, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (updateIdentity_19 n i))).eventually (k3 i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q q1Impl _ q2Impl using fun i => xMembership_5 a (k1Impl i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (updateIdentity_19 w i)).symm)
  exact ⟨q, fun i _ => q1Impl i, (iffSepNeIff L (fun i _ => k1Impl i (q1Impl i)) v).2 q2Impl⟩
include finrankEqSubmodule L'
theorem expIdentity_5 {Z} (s : Z ⊆ pXImpl B r j) : fixedFieldMemIcc M' (fromBlocksIdentity e '' Z) = up (B'.X _) (intermediateFieldIdentity (co M') θ') (fromBlocksIdentity e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ fixedFieldMemIcc M' {fromBlocksIdentity e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := zModIff a finrankEqSubmodule (s m)
      ⟨subringIdentity a x t o, p, m, (L'.sep _ t _ (subringIdentity a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => lieSubset (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (zModIff a finrankEqSubmodule (s m)) _ u).1 v)⟩
theorem isAlgClosedIsLocalRing (l1 : LieMinpolyIdentityCondition) (bkImpl : IdealInjectiveCondition) : ClosedImpl (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (co M') θ')) (up (B'.X _) (intermediateFieldIdentity (co M') θ') (fromBlocksIdentity e) (pXImpl B r j)) := by
  obtain ⟨-, boundedDegreeRename_2, ⟨k, hk⟩, -⟩ := bkImpl g r j B B' e finrankEqSubmodule
  refine closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (intermediateFieldIdentity (co M') θ') (fromBlocksIdentity e) (pXImpl B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨zModIff a finrankEqSubmodule m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show submoduleSubmodule k (fromBlocksIdentity e p) = fromBlocksIdentity e '' pXImpl B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (boundedDegreeRename_2 q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ zModIff a finrankEqSubmodule s, q, y⟩⟩, expIdentity_5 a x finrankEqSubmodule L' subset_rfl] at this
  exact z ((closedIffMvPolynomial.1 this).2 w u n)
include L
theorem idealMemAdjoin (natDegreeBound : M ∣ M') (u : p ∈ pXImpl B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ pXImpl B r j, eval (intermediateFieldIdentity (co M') θ' (fromBlocksIdentity e q)) Q = μ q * idealMvPolynomial_4 M θ q i := by
  have bbImpl := OptimalSubvarieties.matrixInProof_45.mulMembershipSumEqZero a.b.hB1
  obtain ⟨-, maxLeMaxRightMap, -, _, b⟩ := L.subMembership
  obtain ⟨m0', -, ⟨_, _, relativeInequalityAtValuation⟩, _, b'⟩ := L'.subMembership
  obtain ⟨ι, hι⟩ := (bbImpl g r j M).2 M' m0' natDegreeBound
  choose μ n q hq using matrixEqMul_59 a bbImpl m0' (dvd_trans (by norm_num) relativeInequalityAtValuation.maxIdentity.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (zModIff a finrankEqSubmodule u))
  obtain ⟨l, -, primeInProof⟩ := b.full
  obtain ⟨_ | l', analyticAtInProof, hMatrixNonnegIdentity⟩ := b'.full
  · exact absurd analyticAtInProof (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (fromBlocksIdentity e t).2 i₂ ^ j * co M' (fromBlocksIdentity e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (appIdentity_4 x maxLeMaxRightMap j _ e finrankEqSubmodule).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (primeInProof (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (hMatrixNonnegIdentity l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (subMembershipLePow x.lv _ natDegreeBound v)⟩
  obtain ⟨G, g1, g2⟩ := mvPolynomialIdentity_6 {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (zModIff a finrankEqSubmodule v).2, show F (fromBlocksIdentity e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (fromBlocksIdentity e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, SubmoduleFinAttributeCandData.intermediateFieldIdentity]; ring
theorem fin {W} (c : ClosedImpl (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, ClosedImpl (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (co M') θ')) Y ∧ SiegelModularVarieties.F.dim (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (co M') θ')) Y = SiegelModularVarieties.F.dim (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (co M') θ')) W) ∧
      ∀ q ∈ pXImpl B r j, q ∈ mulIdentity_9 (pXImpl B r j) (idealMvPolynomial_4 M θ) (fromBlocksIdentity e) W ↔ fromBlocksIdentity e q ∈ ⋃₀ 𝒞 := by
  have bbImpl := OptimalSubvarieties.matrixInProof_45.mulMembershipSumEqZero a.b.hB1
  have maxLeMaxRightMap := L.subMembership.2.1
  obtain ⟨m0', -, ⟨_, _, relativeInequalityAtValuation⟩, _, b'⟩ := L'.subMembership
  have mb' := a.b.extInProof_2 _ (r * j) M' _ _ relativeInequalityAtValuation
  have s := (closedIffMvPolynomial.1 c).1
  refine ⟨{Y | (∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B'.D.subMembership 1, Y = valuationStrictBound γ δ '' W) ∧ ∀ q ∈ pXImpl B r j, fromBlocksIdentity e q ∈ Y → q ∈ mulIdentity_9 (pXImpl B r j) (idealMvPolynomial_4 M θ) (fromBlocksIdentity e) W},
    (isRatInProof_3 a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.conjInProof_25 _ _ _ _ (rangeWittVector a x mb' b' u v)).2 W c
    rw [show valuationStrictBound γ δ '' W = SiegelModularVarieties.F.evalDistinct (fun p z => p ∈ B'.X _ ∧ z = valuationStrictBound γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y y1Impl y2 using (iffSepNeIff L v u).1 w
    have g2 := fun i => OptimalSubvarieties.baseVarInProof_2 a.l (g1 i)
    obtain ⟨β, b1Impl, b2Impl⟩ := arithmeticActionEqMatrix_3 a bbImpl j γ g2
    obtain ⟨η, h1, h2⟩ := (appIdentity_4 x maxLeMaxRightMap j _ e finrankEqSubmodule).2 δ d1
    have piNormLeIffOfNonnegNormSumLe : ∀ t ∈ pXImpl B r j, valuationStrictBound β η (fromBlocksIdentity e t) = fromBlocksIdentity e fun i => valuationStrictBound (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (b2Impl _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, b1Impl, η, subMembershipLePow x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, z1Impl, z2Impl⟩ => ?_⟩, _, m,
      (piNormLeIffOfNonnegNormSumLe p v).trans (congrArg _ (funext fun i => by rw [y2 i, y1Impl i]; rfl))⟩
    have o' : (fun i => valuationStrictBound (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ pXImpl B r j := fun i _ => subsemiringDepMemOfEqOfMemMem a x (OptimalSubvarieties.baseVarInProof_3 a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', invNeZeroSmulSmul ((iffSepNeIff L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← subringEqNorm a b1Impl η (zModIff a finrankEqSubmodule o'), piNormLeIffOfNonnegNormSumLe _ o', show (fun i => valuationStrictBound (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← z2Impl, subringEqNorm a b1Impl η (s z1Impl)]
    exact z1Impl
theorem comapIffValuation (l1 : LieMinpolyIdentityCondition) (bkImpl : IdealInjectiveCondition) (natDegreeBound : M ∣ M') : submonoidEnd_2 (pXImpl B r j) (B'.X _) (idealMvPolynomial_4 M θ) (intermediateFieldIdentity (co M') θ') (fromBlocksIdentity e) :=
  ⟨gMemIdeal L, L'.mod, zModIff a finrankEqSubmodule, isAlgClosedIsLocalRing a x finrankEqSubmodule L' l1 bkImpl, fun _ => idealMemAdjoin a x finrankEqSubmodule L L' natDegreeBound, fun _ => fin a x finrankEqSubmodule L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (MixedShimura.NumberFieldLogHeightCondition_2.continuousOnGt_2 a x L.subMembership.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (MixedShimura.NumberFieldLogHeightCondition_2.continuousOnGt_2 a x L'.subMembership.2.2.2.choose_spec c).comp continuousInProof_55.continuousOn (zModIff a finrankEqSubmodule)⟩, fun _ u _ => mvPolynomialIffAeval a x L u⟩
omit finrankEqSubmodule L L'
theorem expIdentityClosed (l1 : LieMinpolyIdentityCondition) (bkImpl : IdealInjectiveCondition) : MatrixUnivCondition := by
  intro g r j B B' e finrankEqSubmodule M M' κ κ' _ _ θ θ' natDegreeBound L L'
  have h := comapIffValuation a x finrankEqSubmodule L L' l1 bkImpl natDegreeBound
  have totalDegreeIffEval : MatrixSubmoduleCondition := fun _ _ _ _ => Z.A.zeroLocusSubsetClosure
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [expIdentity_5 a x finrankEqSubmodule L' (closedIffMvPolynomial.1 c).1]
    exact h.closedInProof_18 c
  · rw [expIdentity_5 a x finrankEqSubmodule L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.closedConditionMulIdentity a.G totalDegreeIffEval o s, h.dimIdentity_16 a.G totalDegreeIffEval o s⟩
end MixedShimuraBounds.T
