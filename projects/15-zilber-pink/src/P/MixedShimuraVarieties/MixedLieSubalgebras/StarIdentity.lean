import P.MixedShimuraVarieties.MixedLieSubalgebras.RenameIsHomogeneousPull
import P.PureShimuraVarieties.ShimuraDatumOperations.ApplyMulVecLinApply

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.matrixInProof_16
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.T MixedShimura.J MvPolynomial Filter Topology Metric Matrix
open SiegelModularVarieties (IdealIndRenameBindData OpensDifferentiableAtToMulData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open OptimalSubvarieties (baseVarInProof co detNeAlgebraMap Ox)
open OptimalSubvarieties.N (invNeZeroSmulSmul mvPolynomialIdentity_25 ackMembershipMembership wSubsetX_2)
open OptimalSubvarieties.C (mulNeZeroSmulSmul)
open OptimalSubvarieties.hFMembershipIdentity (box LieSubringCondition_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ}

def subringInProof_35 (b : ℕ) (p : B.P r) : Prop := MixedSiegelBounds.MorGtSubringCondition p.1 ∧ PureShimuraBounds.mvPowerSeries B.D b p.2
def zilberPinkConjectureEqToL (l : B.L r) : Set (B.P r) := {z | IntegralIdentityLogCondition l z}
theorem xMembershipSubset {l : B.L r} : zilberPinkConjectureEqToL l ⊆ B.X r := fun _ h => MixedShimura.L.xMembership_6 h.1.1 h.2.1

theorem continuousLinearMapProj {D : Dt} {U : CoeffConstantZeroCondition D.n} {y v} (o : D.SubSubmoduleCondition U y) (h : D.AddSubmonoidFormIsHomogeneousData U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := TorCondition.aMemW_3 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← TorCondition.castInProof]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := TorCondition.wEqZero o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := TorCondition.aMemW_3 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (isKillingDistinct D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [TorCondition.castInProof] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem mvPolynomialLeFinrank (x : LieCanonicalHeightsAddBoundGraphData) (ms : LieSubringCondition_3 g r e) {b' : ℕ} (fractionRingAlgebraMap : ∀ y : B.P r, subringInProof_35 b y → PureShimuraBounds.mvPowerSeries B.E b' (B.filterInProof_4 y)) (leCiSupBddAboveRangeLe : PureShimuraBounds.FlipConditionCondition B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, subringInProof_35 b y → IntegralIdentityLogCondition l y → TotalDegreeCondition l N → zilberPinkConjectureEqToL l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ OptimalSubvarieties.hFMembershipIdentity.mvPolynomialEqAdjoin t.1 ∧ B.E.IntegralIdentityLogCondition (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.filterInProof_4 z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (MixedSiegelBounds.S.boxLePow _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := MixedSiegelBounds.S.finrankEqSubmodule (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.submoduleSpanInduction ad.2
  obtain ⟨v, p⟩ := ((x.addBound_3 _ _ _ n).2.1 N').1 s2
  have dt : OptimalSubvarieties.N.existsMvPolynomialIdeal (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = OptimalSubvarieties.integralBound l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((leCiSupBddAboveRangeLe _ _ _ _ (fractionRingAlgebraMap y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.IntegralIdentityLogCondition · (B.filterInProof_4 z)) (continuousLinearMapProj n p)))⟩
  rw [OptimalSubvarieties.hFMembershipIdentity.mvPolynomialEqAdjoin, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def addSubgroupToAffine (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), SiegelOptimalBounds.MvPolynomialEvalCondition_5 (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ PureShimuraBounds.mvPowerSeries B.D b p.2 ∧ IntegralIdentityLogCondition l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ IntegralIdentityLogCondition l (x t)
def starIdentity_3 (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.idealMvPowerSeries ∩ Z.Z ∧ intermediateFieldIdentity D.θ θ z c₀ ≠ 0 ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ z ∘ j = s

variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) {c₁ : ℝ} {𝒯} (hg : OptimalSubvarieties.ValuationCondition g M c₁ 𝒯) {finiteSet} (hb : B.D.Base M θ finiteSet)
include a hb
theorem logLeFinrank (x₀ : LieCanonicalHeightsAddBoundGraphData) (expLeNorm : IsOpenIsConnectedCondition_2) {K : ℕ} (cn : addSubgroupToAffine (intermediateFieldIdentity (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : IsOpenIsConnectedCondition (B.X r) (intermediateFieldIdentity (co M) θ) b W) (l : B.L r)
    (addBound_2 : {z ∈ zilberPinkConjectureEqToL l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, subringInProof_35 b p ∧ IntegralIdentityLogCondition l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (xMembershipSubset (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := cn l _ T h1.aevalEqRange (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, xMembershipSubset (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, y1Impl, -, y2, -⟩ := submoduleSubmoduleMembership x₀ expLeNorm x1 (P := fun z => z ∈ zilberPinkConjectureEqToL l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (OptimalSubvarieties.N.compOfEqDifferentiableAtGt a.b x1.1 M i.1).mul (differentiableOnPiBallGt x1 hb i.2)) (ballInProof_3 x1) ((m _ x2Impl).2 k)] with t t1 t2
    exact ⟨(powBoundInProof_2 t t1).2, (h3 _ (powBoundInProof_2 t t1).1.1).2 ⟨(powBoundInProof_2 t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := y1Impl.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (pEqZ x₀ (ballInProof_3 y1Impl t t1) (ballInProof_3 y1Impl 0 z0) (funext fun i => (addBound_2.image fun z => contDiffAtEqFderiv z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (recBallGt y1Impl i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem memSep {γ δ} (u : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) (v : δ ∈ B.D.subMembership M) {z : B.P r} (m : z ∈ B.X r) (m' : valuationStrictBound γ δ z ∈ B.X r) :
    IdealIndRenameBindData (intermediateFieldIdentity (co M) θ z) (intermediateFieldIdentity (co M) θ (valuationStrictBound γ δ z)) :=
  mulNeZeroMulMulMulCommMap ((((a.b.extInProof_2 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : OptimalSubvarieties.distLeAdd g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem starIdentity_57 : IsOpenIsConnectedCondition (B.X r) (intermediateFieldIdentity (co M) θ) b (starIdentity_3 D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨OptimalSubvarieties.C.finsuppSupportedIUnionNe (a.b.extInProof_2 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => intermediateFieldIdentity D.θ θ z (j i) = s i * intermediateFieldIdentity D.θ θ z c₀)
      (fun i (z : B.P r) => OptimalSubvarieties.optionEquivLeftEqZero Z.β (co M z.1) i = OptimalSubvarieties.optionEquivLeftEqZero Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => intermediateFieldIdentity D.θ θ z c₀ = 0) (Sum.elim (fun i z => OptimalSubvarieties.optionEquivLeftEqZero Z.β (co M z.1) i = 0)
      fun i z => OptimalSubvarieties.optionEquivLeftEqZero Z.β' (co M z.1) i = 0), ZsImpl.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (spanMembership_3 n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25, mul_assoc]; rfl
    · refine (evalIdentity_205 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25]; rfl
  · rintro (i | i | i)
    · refine (spanMembership_3 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← mvPolynomialIdentity_25]; rfl
    · refine (evalIdentity_205 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← mvPolynomialIdentity_25]; rfl
    · refine (evalIdentity_205 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← mvPolynomialIdentity_25]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, a4Impl⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun a4Impl i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, a4Impl, ackBound_2⟩ => ⟨⟨⟨m.1, fun i => ⟨a4Impl i, ackBound_2 i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem starIdentityCountable {S : Set (B.P r)} (nonnegativeStarIdentity : S ⊆ B.X r)
    (hc : (totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ '' {τ ∈ S | intermediateFieldIdentity D.θ θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | starIdentity_3 D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | starIdentity_3 D θ c₀ j s Z T ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, nonnegativeStarIdentity h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | starIdentity_3 D θ c₀ j s Z T ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := countableMemPts (B := B) (r := r)
  refine ((Set.countable_univ (α := SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n)).image2 ((a.b.conjInProof_11 g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => valuationStrictBound γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := MixedShimura.M.neIffMulNeZeroIff_2 (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨intermediateFieldIdentity D.θ θ T c₀ / intermediateFieldIdentity D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul, intermediateFieldIdentity, evalEqSuccAbove]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, b1Impl, T', b2Impl, b3Impl⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, b4Impl, pointSubmoduleLePow⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = valuationStrictBound γ δ (T', T₁.2) := Prod.ext b3Impl pointSubmoduleLePow
  exact ⟨(γ, δ), trivial, T', ⟨b2Impl, (((starIdentity_57 a hg hb c₀ j s d1 d2).evalIffAeval (z := (T', T₁.2)) ⟨b2Impl.1, a0.2⟩ a3
    (memSep a hg hb b1Impl b4Impl ⟨b2Impl.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, subringInProof_35 b (valuationStrictBound γ δ z))
  {G : Finset (SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n)} (hG : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, ∃ t ∈ G, baseVarInProof t.1 ∧ t.2 ∈ B.D.subMembership 3 ∧
    t.1⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M ∧ t.2⁻¹ * δ ∈ B.D.subMembership M) {𝒩 : Finset (Set (B.P r))} (subringInProof_503 : ∀ l y, subringInProof_35 b y → IntegralIdentityLogCondition l y → TotalDegreeCondition l N → zilberPinkConjectureEqToL l ∈ 𝒩)
include x₀ traceMemSpan l1 red hG subringInProof_503
theorem idealEqLog {S : Set (B.P r)} (h : EncArrTopEncData M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, baseVarInProof t.1 ∧ t.2 ∈ B.D.subMembership 3 ∧ zilberPinkConjectureEqToL l ∈ 𝒩 ∧ subringInProof_35 b y ∧
    IntegralIdentityLogCondition l y ∧ IdealIndRenameBindData (intermediateFieldIdentity (co M) θ q) (intermediateFieldIdentity (co M) θ (valuationStrictBound t.1⁻¹ t.2⁻¹ y)) ∧ S = SubmoduleFinAttributeCandData.fixedFieldMemIcc M (valuationStrictBound t.1⁻¹ t.2⁻¹ '' zilberPinkConjectureEqToL l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, IntegralIdentityLogCondition l x → submoduleSubmodule l x = zilberPinkConjectureEqToL l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M → δ ∈ B.D.subMembership M → ∀ p ∈ B.X r, valuationStrictBound γ δ p ∈ B.X r := fun u v p h =>
    ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l u) h.1, mvPolynomialInProof_2.arithmeticActionMembership x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, aevalIff_2⟩ := red x (xMembershipSubset ad)
  obtain ⟨_, -, -, -, t⟩ := (traceMemSpan g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, t3Impl, univPiFinset, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (t3Impl ad)] at univPiFinset
  obtain ⟨t, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := hG γ i δ d
  refine ⟨t, u1, l', valuationStrictBound γ δ x, primrecGtUnpair, wittVector, subringInProof_503 _ _ aevalIff_2 (t3Impl ad) (t1 N z), aevalIff_2, t3Impl ad, ?_, ?_⟩
  · rw [← mulIdentity_18 a i (OptimalSubvarieties.baseVarInProof_3 a.l primrecGtUnpair) _ _ (xMembershipSubset ad)]
    exact mulNeZeroSmulSmul (invNeZeroSmulSmul (memSep a hg hb e1 e2 (xMembershipSubset ad) (mm e1 e2 _ (xMembershipSubset ad)))) (memSep a hg hb u4 hNLeT_2 (xMembershipSubset ad) (mm u4 hNLeT_2 _ (xMembershipSubset ad)))
  · rw [← univPiFinset, Set.image_image, Set.image_congr fun y (h : y ∈ zilberPinkConjectureEqToL l) => (mulIdentity_18 a i (OptimalSubvarieties.baseVarInProof_3 a.l primrecGtUnpair) _ _ (xMembershipSubset h)).symm]
    refine Set.Subset.antisymm ((lieSubset fun y hy => ?_).trans (equivMulRight a ?_)) ((lieSubset ?_).trans (equivMulRight a xMembershipSubset))
    · exact ⟨_, inv_mem u4, _, inv_mem hNLeT_2, _, ⟨y, hy, rfl⟩, (subringEqNorm a (OptimalSubvarieties.baseVarInProof_2 a.l u4) _ (xMembershipSubset hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 hNLeT_2 _ (xMembershipSubset hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, hNLeT_2, y, hy, rfl⟩

theorem ncardLeCard : {S : Set (B.P r) | subMembershipSubalgebra M 𝔲 S ∧ EncArrTopEncData M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => SubmoduleFinAttributeCandData.fixedFieldMemIcc M (valuationStrictBound x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := idealEqLog a x₀ hg hb traceMemSpan l1 red hG subringInProof_503 h.2
    (e.ge (xMembership (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, zilberPinkConjectureEqToL l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem cardBox (expLeNorm : IsOpenIsConnectedCondition_2) {K w : ℕ} (cn : addSubgroupToAffine (intermediateFieldIdentity (co (r := r) M) θ) b K) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : SiegelModularVarieties.F.ClosedImpl (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity (intermediateFieldIdentity D.θ θ)) S) (h : EncArrTopEncData M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ '' {τ ∈ S | intermediateFieldIdentity D.θ θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ intermediateFieldIdentity D.θ θ p c₀ ≠ 0 ∧ totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, IdealIndRenameBindData (intermediateFieldIdentity D.θ θ p) (intermediateFieldIdentity D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (Ox r → SiegelModularVarieties.toLexInProof g M) * (G.card * 𝒩.card)) := by
  classical
  have submoduleInProof_8 := a.b.extInProof_2 g r M _ _ hg
  choose Z z1Impl z2Impl using OptimalSubvarieties.C.tMembership_3 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (z1Impl o i).trans_lt d3
  obtain ⟨n, hn⟩ := OptimalSubvarieties.C.degreeEqN D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, baseVarInProof t.1 ∧ t.2 ∈ B.D.subMembership 3 ∧ zilberPinkConjectureEqToL l ∈ 𝒩 ∧ subringInProof_35 b y ∧ IntegralIdentityLogCondition l y ∧
      S = SubmoduleFinAttributeCandData.fixedFieldMemIcc M (valuationStrictBound t.1⁻¹ t.2⁻¹ '' zilberPinkConjectureEqToL l) ∧ starIdentity_3 D θ c₀ j s (Z o) (valuationStrictBound t.1⁻¹ t.2⁻¹ y) ∧
        IdealIndRenameBindData (intermediateFieldIdentity D.θ θ p) (intermediateFieldIdentity D.θ θ (valuationStrictBound t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := wSubsetX_2 cl a1
    choose o ho using (submoduleInProof_8.off p.1 m.1).2
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := (a.b.conjInProof_11 g r M _ _ hg 𝔲 D).2 _ p.1 (z2Impl o p.1 m.1 ho)
    obtain ⟨-, -, -, n2Impl⟩ := ((a.l.extInProof_3 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, n2Impl.ge ⟨_, (b4Impl.self_of_nhdsWithin m.1).1, rfl⟩, (b4Impl.self_of_nhdsWithin m.1).2⟩
    have subDep_3 : IdealIndRenameBindData (intermediateFieldIdentity D.θ θ p) (intermediateFieldIdentity D.θ θ (q, p.2)) :=
      mulNeZeroMulMulMulCommMap ((D.sep _ m.1 q q1Impl.1).2 (OptimalSubvarieties.xMembership _ q1Impl)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := idealEqLog a x₀ hg hb traceMemSpan l1 red hG subringInProof_503 h (ackMembershipMembership cl a1 (b := (q, p.2)) ⟨q1Impl.1, m.2⟩ subDep_3)
    have m' : valuationStrictBound t.1⁻¹ t.2⁻¹ y ∈ B.X r := wSubsetX_2 cl (ofRealInv.ge (xMembership ⟨y, hRLeY, rfl⟩))
    obtain ⟨hAddEqCastAdd, hMulEqCastMul⟩ := MixedShimura.M.neIffMulNeZeroIff_2 maxInProof (valueNeZero_49 (OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, y1Impl, y2, hRLeY, ofRealInv, ((starIdentity_57 a hg hb c₀ j s d1 (d2 o)).evalIffAeval (z := (q, p.2)) ⟨q1Impl.1, m.2⟩ m' maxInProof).1
      ⟨⟨b3Impl q1Impl, q2Impl⟩, ?_⟩, mulNeZeroSmulSmul subDep_3 (mulNeZeroMulMulMulCommMap (OptimalSubvarieties.C.powNeZeroDegreeIdentity hn hAddEqCastAdd) hMulEqCastMul)⟩
    obtain ⟨t, t0, e⟩ := subDep_3
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, totalDegreeEqAeval, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t k1Impl l y k2Impl k3 k4 k5 k6 frameInProof_6 frameInProof_7 frameInProof_21 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := Ox r → SiegelModularVarieties.toLexInProof g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, zilberPinkConjectureEqToL (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨k1Impl p, k4 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ zilberPinkConjectureEqToL (l p) = zilberPinkConjectureEqToL (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := OptimalSubvarieties.baseVarInProof_3 a.l (k2Impl p₁)
  have addBound_2 := (starIdentityCountable a hg hb c₀ j s d1 (d2 (o p₁)) (wSubsetX_2 cl) hc).image (valuationStrictBound (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace addBound_2 : {z ∈ zilberPinkConjectureEqToL (l p₁) | starIdentity_3 D θ c₀ j s (Z (o p₁)) (valuationStrictBound (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine addBound_2.mono fun z u => ?_
    exact ⟨_, ⟨(frameInProof_6 p₁).ge (xMembership ⟨z, u.1, rfl⟩), u.2⟩, subringEqNorm a i _ (xMembershipSubset u.1)⟩
  have := logLeFinrank a hb x₀ expLeNorm cn ((starIdentity_57 a hg hb c₀ j s d1 (d2 (o p₁))).pull (isHomogeneousMemAlgebraMap a x₀ hg.maxIdentity.1 (dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1) hb i
    (inv_mem (k3 p₁)))) (l p₁) addBound_2 (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨k5 p, (hU p hp).2.2.le (k6 p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact frameInProof_7 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (mulNeZeroSmulSmul (frameInProof_21 p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact invNeZeroSmulSmul (frameInProof_21 p'))))] at this
  omega
end MixedShimuraBounds.matrixInProof_16
