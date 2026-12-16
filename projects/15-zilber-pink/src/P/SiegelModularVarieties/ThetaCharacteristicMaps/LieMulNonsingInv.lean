import P.SiegelModularVarieties.ThetaCharacteristicMaps.MulEqToSubmodule
import P.SiegelModularVarieties.ThetaCharacteristicMaps.TraceJSquared
import P.SiegelModularVarieties.ProductLieSubalgebras.EvalEqZero
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixInProof_484 (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lieInProof_8 (fun Y => constantCoeffEqAdd false true Y = 0 ∧ constantCoeffEqAdd true false Y = 0 ∧
    constantCoeffEqAdd true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [addIdentity_256, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [matrixMapZeroEq, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [subIdentity_42, mulIdentity_71, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact wMembership h.2.2 k.2.2
theorem integralBoundMembership_11 {𝔪 : Lie (g + r)} {Y} (h : Y ∈ OptimalSubvarieties.integralBound (matrixInProof_484 𝔪)) : constantCoeffEqAdd true true Y ∈ OptimalSubvarieties.integralBound 𝔪 :=
  algebraMapIff_5.2 fun l => (algebraMapIff_5.1 h l).2.2
def lieInProof_7 (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := lieInProof_8 (fun A => (∃ c, ConeCondition c A) ∧ coeffMembership A ∈ 𝔪) ⟨⟨0, coneCondition_4⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := evalIffAeval g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(evalIffAeval g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.colIdentity b⟩, by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 a b, coeffMembershipIdentity_4 b a]; exact wMembership h k⟩
theorem xMemSubmodule_4 {𝔪 : Lie g} {Y : matrixSymplecticGroup (g + r) ℂ} {X : matrixSymplecticGroup g ℝ} (h : Y ∈ OptimalSubvarieties.integralBound (lieInProof_7 r 𝔪)) (e : coeffMembership Y = matrixInProof_12 X) : X ∈ submoduleInProof_2 𝔪 :=
  (matrixIffSubmoduleMatrix (U := 𝔪.toSubmodule)).1 (e ▸ submoduleMatrixIff.2 fun l => (algebraMapIff_5.1 h l).2)
theorem nonsingInvNonsingInvMulAssoc {G : ℕ} {α : matrixSymplecticGroup G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : SiegelModularVarieties.numberFieldHeight α a b) : SiegelModularVarieties.numberFieldHeight α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem submoduleSpanInduction_2 : IsSymmSubCondition (subInProof_28 r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace frameInProof
variable (F : frameInProof) {T : Pt (g + r)} {𝔲 : Sub r}
include F
theorem continuousLinearMapProj (evalIdentity_55 : LieIntegralBoundCondition_2) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → Pt (g + r)) (N : ℕ), (∀ j, MorGtSubmoduleCondition c (a j)) →
    TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) N → ∃ 𝔮, TotalDegreeCondition 𝔮 ((N + 2) ^ e) ∧ OptimalSubvarieties.subDep (a true) ≤ 𝔮 ∧ 𝔮 ≤ closedBallMembership ⊥ (a true) ∧
      ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T) → grImpl (T true) ∈ OptimalSubvarieties.integralBound (OptimalSubvarieties.subDep (a true)) := by
  obtain ⟨e, evalIdentity_55⟩ := evalIdentity_55 (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.fromRowsEq fun j => (ha j).1
  have ad := F.lieIffLie m subInProof_68
  obtain ⟨h, _, h1, h2, -⟩ := evalIdentity_55 _ _ N (((F.hCardBound_3 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have b1Impl : grImpl (powIdentity_2 a) ∈ OptimalSubvarieties.integralBound (matrixInProof_484 (OptimalSubvarieties.subDep (a true))) := algebraMapIff_5.2 fun l => by
    rw [gb, mulIdentityEq _ (map_zero l)]
    exact ⟨mulIdentitySubmatrixApplyEq _ _ _, mulIdentitySubmatrixApplyEq _ _ _, by rw [mulIdentitySubmatrixApplyEq, if_pos rfl]; exact algebraMapIff_5.1 (F.subDep_2 (ha true).1).2.2 l⟩
  have b2Impl : lieInProof_2 ⊥ (powIdentity_2 a) ≤ matrixInProof_484 (OptimalSubvarieties.subDep (a true)) := sup_le (F.subDepLeU m b1Impl) (botBound _)
  let 𝔮 : Lie (g + r) := lieInProof_8 (fun A => ∃ Y ∈ closedBallMembership ⊥ (powIdentity_2 a) ⊓ matrixInProof_484 ⊤, constantCoeffEqAdd true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, wMembership h k, by rw [subIdentity_42, mulIdentity_71, mulIdentity_71, h.2.1, k.2.1]; simp⟩)
  have q1Impl : ∀ Y ∈ closedBallMembership ⊥ (powIdentity_2 a), constantCoeffEqAdd true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨y1Impl, y2⟩ := lieIff.1 hY
    obtain ⟨d, y2⟩ := aevalIff_7.1 y2
    refine ⟨mvPolynomialIdentity_20 fun j => constantCoeffEqAdd j j Y, ⟨lieIff.2 ⟨fun b hb => ?_, aevalIff_7.2 ⟨d, coneCondition_3 y2.constantCoeffEqAdd⟩⟩, mulIdentitySubmatrixApplyEq _ _ _, mulIdentitySubmatrixApplyEq _ _ _,
      trivial⟩, mulIdentitySubmatrixApplyEq _ _ _⟩
    obtain ⟨k1Impl, k2Impl, -⟩ := b2Impl hb
    obtain ⟨k3, k4, -⟩ := b2Impl (y1Impl b hb)
    refine (congrArg (· ∈ lieInProof_2 ⊥ (powIdentity_2 a)) (yEqZ fun s t => ?_)).mpr (y1Impl b hb)
    rw [subIdentity_42, mulIdentity_202, mulIdentity_330]
    cases s <;> cases t
    · rw [subIdentity_42, mulIdentity_71, mulIdentity_71, k1Impl, k2Impl]; simp
    · rw [k1Impl, k3]; simp
    · rw [k2Impl, k4]; simp
    · rw [subIdentity_42, mulIdentity_71, mulIdentity_71, k1Impl, k2Impl]; simp
  refine ⟨𝔮, ⟨1, baseVarInProof_6, ?_⟩, F.subDepLeU (ha true).1 (algebraMapIff_5.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have y1Impl : Y ∈ Submodule.span ℚ (Set.range fun k => derivationInProof (h k)) := aMemU (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact submoduleMatrixMembership (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (toCMemIntegralBound_2 hY.1)))
    refine (Submodule.mem_comap (f := msInProof_2 true true)).1 (Submodule.span_le.2 ?_ y1Impl)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨q1Impl _ (aMemU (K := ℂ) (U := (closedBallMembership ⊥ (powIdentity_2 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), constantCoeffEqAdd true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (xIdentity_13 _).symm⟩
  · have := q1Impl _ (algebraMapIff_5.1 ad.2.2 l)
    rwa [gb, mulIdentityEq _ (map_zero l), mulIdentitySubmatrixApplyEq, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := integralBoundMembership_11 (integralBoundLeLinearMap b2Impl (F.mulMemIntegralBound m subInProof_68 (toCMemIntegralBound_2 hY.1)))
    rw [gb, subIdentity_42, mulIdentity_202, mulIdentity_330] at this
    exact F.aMembership_24 (ha true).1 subInProof_68 (aevalIff_7.2 ((aevalIff_7.1 (lieIff.1 hY.1).2).imp fun _ h => h.constantCoeffEqAdd true))
      (integralBoundLeLinearMap (le_sup_left.trans (F.lieLeL (ha true).1 subInProof_68)) this)
  · have := integralBoundMembership_11 (F.mvPolynomialEqAdjoin m k b1Impl)
    rwa [(F.fromRowsEq hT).2, mulIdentitySubmatrixApplyEq, if_pos rfl] at this
theorem lieBound_2 (logLeMul : ModelSequenceOfBlowupsCondition) (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) : lieInProof_2 𝔲 T ≤ lieInProof_7 r (SiegelModularVarieties.subDep (rankLeMinpoly T)) :=
  sup_le (F.subDepLeU h (algebraMapIff_5.2 fun l => ⟨⟨_, (F.coneCondition h).matrixIdentity_5 l⟩, by
    change (coeffMembership (grImpl T)).map l ∈ _
    rw [F.coeffMembershipEqMatrix h]
    exact submoduleMatrixIff.1 ((matrixIffSubmoduleMatrix (U := (SiegelModularVarieties.subDep (rankLeMinpoly T)).toSubmodule)).2 ((logLeMul g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨aevalIff_7.1 ((F.lieInProof_15 h u).2.1 x ((le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.coeffMembershipEqB]; exact zero_mem _⟩
theorem coeffMembershipMemSubDep (logLeMul : ModelSequenceOfBlowupsCondition) (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) {A} (hA : A ∈ closedBallMembership 𝔲 T) : coeffMembership A ∈ (SiegelModularVarieties.subDep (rankLeMinpoly T)).normalizer := by
  obtain ⟨c, hc⟩ := aevalIff_7.1 (lieIff.1 hA).2
  refine idealEqLog logLeMul h.2 (xMemSubmodule_4 (integralBoundLeLinearMap (F.lieBound_2 logLeMul h u) (F.mulMemIntegralBound h u (toCMemIntegralBound_2 hA))) ?_)
  rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 hc.matrixInProof_23 (F.coneCondition h), coeffMembershipIdentity_4 (F.coneCondition h) hc.matrixInProof_23, F.coeffMembershipEqMatrix h, matrixIdentity_98, matrixIdentity_25, matrixIdentity_25, matrixIdentity_488]; rfl
theorem addIdentity_129 (t : ℚ) (a a' : matrixSymplecticGroup g ℚ) (v v' : OptimalSubvarieties.subringInProof_9 g r ℚ) (S S' : subalgebraInProof_3 r ℚ) :
    analyticAtIdentity 0 a v S + t • analyticAtIdentity 0 a' v' S' = analyticAtIdentity 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem bIdentity_2 {c c' : ℚ} {a a' : matrixSymplecticGroup g ℚ} {v v' : OptimalSubvarieties.subringInProof_9 g r ℚ} {S S' : subalgebraInProof_3 r ℚ} (h : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem matrixMembership_18 (h : T ∈ detEqUniv g r) : ∃ w ∈ OptimalSubvarieties.subDep T, ConeCondition (-1) w ∧ coeffMembership w = 0 ∧ ∃ v, ∀ (b : OptimalSubvarieties.subringInProof_9 g r ℚ) S,
    analyticAtIdentity 0 0 b S * w - w * analyticAtIdentity 0 0 b S = analyticAtIdentity 0 0 b (bkImpl b v + (2 : ℚ) • S) := by
  obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := F.expGt_5 h
  obtain ⟨v, S', -, -, e⟩ := F.coeffMembershipIdentity_6 w1Impl
  refine ⟨w, finsuppStrictBound, w1Impl, w2Impl, v, fun b S => ?_⟩
  rw [e, w2Impl, F.mulEqAdd_4 _ _ _ _ _ _ filterUpwardsEventuallyGeAtTopGt filterUpwardsEventuallyGeAtTopGt]
  simp
theorem lieMembership (h : T ∈ detEqUniv g r) {b : OptimalSubvarieties.subringInProof_9 g r ℚ} {S} (k : analyticAtIdentity 0 0 b S ∈ closedBallMembership 𝔲 T) : ∃ S', analyticAtIdentity 0 0 b S' ∈ lieInProof_2 𝔲 T := by
  obtain ⟨w, finsuppStrictBound, -, -, v, e⟩ := F.matrixMembership_18 h
  exact ⟨_, e b S ▸ (lieIff.1 k).1 w ((le_sup_left : OptimalSubvarieties.subDep T ≤ lieInProof_2 𝔲 T) finsuppStrictBound)⟩
theorem lieMembership_2 (h : T ∈ detEqUniv g r) {b : OptimalSubvarieties.subringInProof_9 g r ℚ} {S} (k : analyticAtIdentity 0 0 b S ∈ lieInProof_2 (subInProof_28 r) T) :
    analyticAtIdentity 0 0 b 0 ∈ lieInProof_2 (subInProof_28 r) T := by
  obtain ⟨c, hc⟩ := aevalIff_7.1 ((F.lieInProof_15 h submoduleSpanInduction_2).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.coeffMembershipIdentity_6 hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : detNeAlgebraMap g _ ≤ lieInProof_2 (subInProof_28 r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.bIdentity_2 e).2.2 ▸ s), rfl⟩)))
  rw [F.addIdentity_129] at this
  simpa using this
theorem g0Impl (b : OptimalSubvarieties.subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (hc : c.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 b c) ∧ IsUnit (mulMembership 1 b c).det ∧
    (∀ a v S, SubringIsHomogeneousOneData a → mulMembership 1 b c * analyticAtIdentity 0 a v S * (mulMembership 1 b c)⁻¹ =
      analyticAtIdentity 0 a (v - a * b) (S + bkImpl b v - (2 : ℚ)⁻¹ • bkImpl b (a * b))) ∧
    ∀ T ∈ detEqUniv g r, castToBlocks (mulMembership 1 b c)⁻¹ T ∈ detEqUniv g r ∧ castToBlocks (mulMembership 1 b c) (castToBlocks (mulMembership 1 b c)⁻¹ T) = T ∧
      rankLeMinpoly (castToBlocks (mulMembership 1 b c)⁻¹ T) = rankLeMinpoly T ∧ morGt (castToBlocks (mulMembership 1 b c)⁻¹ T) = morGt T - matrixInProof_4 b := by
  obtain ⟨a1, -, a3⟩ := (F.prodEqMul g r).1 ℚ
  have p : mapMatrixIdentity_2 (mulMembership 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.modelInProof g r T h).2.2.2 _ (F.modelInProof_3 g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.l2Impl _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize castToBlocks (mulMembership 1 b c)⁻¹ T = T' at m e
    obtain ⟨b1Impl, b2Impl, -⟩ := (F.maxLeMaxRightMap g r).1 T' m
    have e2 := ((F.maxLeMaxRightMap g r).2.1 _ m.2 (morGt T') _ b2Impl).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : matrixSymplecticGroup g ℚ) = 1 from matrixEqOne_14, Matrix.one_mul, ((F.l2Impl _).2.2.1 _).1] at e2
    have e3Impl := (F.maxLeMaxRightMap g r).2.1 _ m.2 (morGt T' + matrixInProof_4 b) (ssImpl T' + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T')))
      (b2Impl.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (castToBlocks (mulMembership 1 b c)) b1Impl]
    exact ⟨((congrArg rankLeMinpoly e2).trans e3Impl.2.1).symm, eq_sub_of_add_eq ((congrArg morGt e2).trans e3Impl.2.2.1).symm⟩
end frameInProof
theorem mulVecLinInProof_5 {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : Bd K e) (h : SubmoduleSpanCondition U N)
    (le : Fintype.card n * (K * N) ≤ N') : SubmoduleSpanCondition (U.map (matrixInProof_89 ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := matrixInProof_89 ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, valuationLePow_6.1 (xLePow (cardInProof_3 b (valuationLePow_6.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end OptimalSubvarieties.ThetaGaloisOrbits.G
