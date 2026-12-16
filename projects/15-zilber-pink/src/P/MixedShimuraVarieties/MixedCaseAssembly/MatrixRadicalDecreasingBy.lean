import P.MixedShimuraVarieties.MixedCaseAssembly.SubmoduleSubmoduleBound
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt2
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

theorem submoduleSubmoduleEqSubmodule (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.extInProof_3 g r).2.2 _ h.1).2.2.2.2.2 𝔲 subIsSymm).2.1
  have b0Impl : inrGtEqMatrix B (OptimalSubvarieties.detNeAlgebraMap g 𝔲) ≤ ⊥ := fun c hc => B.singleIdentity_6.1 (((LieSubalgebra.mem_bot _).1
    (factorialBoundBound a (lieSubalgebraLieSpanMonoLe ((nonnegativeBound_5 a nu.2.1).1.trans nonnegativeIdentity_2.le) hc))).trans (map_zero _).symm)
  have e3Impl := sub_eq_zero.1 (xEqZero_3.le (submoduleIff_2.2 b0Impl ((minpolyIdentityIdentity_2 (B := B) a sumMemMap nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (inrIdentity_3 i).symm.trans ((congrFun (sub_eq_zero.1 (xEqZero_3.le u.2)) _).trans (inrIdentity_3 i))
  · rw [show B.filterInProof_4 z = B.filterInProof_4 x from congrArg₂ (AdelicGaloisAction.degreeOfEqMinpoly B.e) e3Impl e]; exact ⟨filterMembership h, by simp⟩
theorem botBound (a : SubmoduleFrameSubalgebraEmbGraphData) (𝔩 : SiegelModularVarieties.Lie (g + r)) : OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem aevalEqZero_6 (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) : InfinitePlaceBaseCondition fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, SubSubmoduleCondition l x →
    Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) = minpolyIdentity l x := fun g =>
  PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (fderivGt g) (al g)) (a.b.conjInProof_8 g)) fun M _ ⟨⟨fderivGt, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := funext fun W => propext
      ((((fderivGt r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := OptimalSubvarieties.N.wSubsetX_2 c u
        obtain ⟨v1, v2⟩ := (submoduleSubmoduleEqSubmodule a sumMemMap 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.extInProof_3 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrix_6] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.distBound_6]) v2]))
    have e1 : Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := by unfold SiegelModularVarieties.F.Subvariety; rw [e]
    have e2 : dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := by unfold SiegelModularVarieties.F.dim SiegelModularVarieties.F.chains; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (botBound a _)
open MvPolynomial in
theorem valueEqZero_99 (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (k : OptimalSubvarieties.ConjData) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : ModelInProof X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, Subvariety X (isHomogeneousIdentity θ) (detLog X θ K p) ∧
      dim X (isHomogeneousIdentity θ) (detLog X θ K p) = OptimalSubvarieties.finrankLeMinpoly K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (existsDifferentiableOnMetric θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, p3Impl⟩ := G.f.conjInProof_42 κ K (totalDegreeEqAeval θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (totalDegreeEqAeval θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [OptimalSubvarieties.rationalPointSmul, OptimalSubvarieties.mvPolynomialIdentity_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : aevalIdentity_26 X θ (idealMvPolynomial_5 K (totalDegreeEqAeval θ c p)) = detLog X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.aevalIdentity_3 p hp
  obtain ⟨q1Impl, q2Impl⟩ := (((G.f.coeffX_3 _ _ X θ 𝒯 m).2 c).2 (idealMvPolynomial_5 K (totalDegreeEqAeval θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (totalDegreeEqAeval θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show idealMvPolynomial_5 K (totalDegreeEqAeval θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, totalDegreeEqAeval] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at q1Impl q2Impl
  refine ⟨q1Impl, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.coeffX_2 _ _ X θ 𝒯 m).2 _ c q1Impl ⟨p, OptimalSubvarieties.aMemDetLog _ _ hp, hc⟩, q2Impl, (G.f.submoduleMatrix_25 _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => p3Impl j i

theorem matrixRadicalDecreasingBy (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (sumMemMap : SubMembershipIsFormCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (finsuppAntidiagIffDegree : ModelSubmoduleSubmoduleCondition) : UniqCondition := by
  classical
  intro traceMemSpan l1 expLeNorm fderivGt al finsuppStrictBound ge g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (fderivGt g) (al g)) (PrimesPminLogPminData.depGt (finsuppStrictBound g) (ge g))) (PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (aevalEqZero_6 a sumMemMap fderivGt al g))) ?_
  rintro M M0 ⟨⟨⟨fderivGt, al⟩, finsuppStrictBound, ge⟩, finsuppAntidiagIffDegree, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨finiteSet_3, m₀⟩, fderivGt, -⟩ := fderivGt r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨hMinpolyIdentityPar, m₁⟩, sep⟩ := finsuppAntidiagIffDegree r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.coeffX_2 _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.coeffX_2 _ _ _ _ _ m₁).1
  obtain ⟨-, cp, hUniformBoundsResolveLeft, hSubmoduleMatrix_5, -⟩ := a.G.f.submoduleMatrix_13 _ _ _ n₀
  obtain ⟨int, -, -, hIntSubmoduleMatrix, st⟩ := a.G.f.submoduleMatrix_13 _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := valueEqZero_99 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := valueEqZero_99 a.G a.k m₁
  have fd : ∀ Y, ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ ClosedImpl (B.X r) (mvPolynomialIsHomogeneous_3 (intermediateFieldIdentity 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.subgroupInProof_21 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, k2Impl, k3, -, -, k6⟩ := OptimalSubvarieties.subfieldSubsetK (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at k6
    exact ⟨K, Set.countable_coe_iff.1 k3, OptimalSubvarieties.closedInProof (Subfield.closure_le.2 k6.1) c, k2Impl, k6.2⟩
  have du : ∀ W Y, Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W → ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W ≤ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, k1Impl, k2Impl, k3, k4, k5⟩ := fd Y y
    obtain ⟨q, q1Impl, q2Impl⟩ := (a.G.f.binaryPolynomial _ _ _ _ _ m₀).1 W K w k1Impl
    have hq := (q2Impl q1Impl).1
    refine ⟨_, (g₁ K k3 k5 q hq).1, q2Impl.trans (OptimalSubvarieties.detLogIdentity (((fderivGt K).1 _).1 (OptimalSubvarieties.xMemDetLog _ _ _ q)).1 (OptimalSubvarieties.aMemDetLog _ _ hq)), OptimalSubvarieties.detLogIdentity k2Impl (s q1Impl), ?_⟩
    rw [(g₁ K k3 k5 q hq).2]
    exact ((hSubmoduleMatrix_5 _ _ q2Impl).trans (g₀ K k3 k4 q hq).2.le).trans ((fderivGt K).2 q hq).2.1
  have eq₁ : ∀ W W', Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W → Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W' ≤ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((fderivGt ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 primrecGtUnpair using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (finsuppStrictBound r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := dimIdentity_4 a.G.f.submoduleMatrix_13 n₁ z₀
  obtain ⟨⟨l₀, y₀, z1Impl, z2Impl, rfl⟩, powMemAddSubmonoid⟩ := z₀.1
  obtain ⟨K, k1Impl, k2Impl, k3, k4, k5⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.binaryPolynomial _ _ _ _ _ m₁).1 W K w.1 k1Impl
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', oneMemPow, powBoundInProof⟩ := (a.G.f.binaryPolynomial _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 k1Impl
  have hp' := (powBoundInProof oneMemPow).1
  have par := (sep p hp p' hp').2 oneMemPow
  have oneBound : submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) p' ⊆ detLog (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) K p' := fun z u => powBoundInProof (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', hValueNeZero_29, e'⟩ := (sep p' hp' z hz).2 (xMembership u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero hValueNeZero_29 s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K k3 k4 p' hp'
  have e₁ := ((fderivGt K).2 p' hp').2.2 oneBound
  have e₂ := (hIntSubmoduleMatrix _ _ (p2.trans (OptimalSubvarieties.detLogIdentity_2 K par).ge)).trans (g₁ K k3 k5 p' hp').2.le
  have subtypeRange := OptimalSubvarieties.detLogIdentity (((fderivGt K).1 W).1 k2Impl).1 (OptimalSubvarieties.N.ackMembershipMembership k2Impl p1 hp' par)
  obtain ⟨Y, y1Impl, y2⟩ := (hUniformBoundsResolveLeft _ c1 fun Y y => y.1.1.1).2 _ s₀ ((subtypeRange.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := existsSSupMemDim a.G.f.submoduleMatrix_13 n₀ (submoduleInProof_61 M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := primrecGtUnpair Y y1Impl.1.1 W₁ v2
  have d₁ := dimIdentity_4 a.G.f.submoduleMatrix_13 n₀ le
  have d₂ := dimBound_11 (X := B.X r) (𝓕 := isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (subMembershipSubalgebra := submoduleInProof_61 M ⊥) ⟨l₀, y₀, z1Impl, botBound a _, rfl⟩ (subtypeRange.trans powMemAddSubmonoid)
  have ul : OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, f3Impl, f4, f5, pairIdentity_2, -⟩, -⟩ := l2Impl g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := expLeNorm g r B _ Ω Φ ((fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => valuationStrictBound q.1 q.2 '' submoduleSubmodule l x) ''
      {q | OptimalSubvarieties.baseVarInProof q.1 ∧ q.2 ∈ B.D.subMembership 3}) f1 (f2.isConnected ⟨0, f3Impl⟩) pairIdentity_2 (f5.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (traceMemSpan g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, f3Impl, (f1.eventually_mem f3Impl).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (oneBound (f5.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨OptimalSubvarieties.baseVarInProof_2 a.l i, subMembershipLePow x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (traceMemSpan g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (f5.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨j1Impl, j2Impl, -⟩ := (a.l.extInProof_12 g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (submoduleSubmoduleIff_6 a (nu p' hp').1 j1Impl).1 fun T u => j2Impl.ge (h' (a := (T, p'.2)) ((submoduleSubmoduleEqSubmodule a sumMemMap 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (OptimalSubvarieties.traceDivisibility a.G a.l (OptimalSubvarieties.baseVarInProof_3 a.l i) (OptimalSubvarieties.derivationInProof_5 γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.extInProof_12 g r _ _ j1Impl).2.2.2.2 S (ev (OptimalSubvarieties.N.submoduleMatrixBound_3 a.l 𝒟.symm hp'.1
      ⟨OptimalSubvarieties.matrixInProof_12 (OptimalSubvarieties.matrixInProof_4 S), Submodule.subset_span ⟨S, s1, by ext; simp [OptimalSubvarieties.matrixInProof_12, OptimalSubvarieties.matrixInProof_4]⟩, rfl⟩))
  obtain ⟨W', b1Impl, b2Impl, b3Impl, b4Impl⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans y1Impl.1.2) le.1.2)
  obtain ⟨W'', pointSubmoduleLePow, -, phiInProof, phiInProof_2⟩ := du _ _ s₀ (int _ _ w.1.1 b1Impl.1) (Set.subset_inter subtypeRange (v1.trans b2Impl))
  have aclInProof : W ⊆ W' := (eq₁ _ _ pointSubmoduleLePow w.1 (phiInProof.trans Set.inter_subset_left) (by omega)).ge.trans (phiInProof.trans Set.inter_subset_right)
  have d₃ := dimBound_11 (X := B.X r) (𝓕 := isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) (subMembershipSubalgebra := submoduleInProof_61 M 𝔲) ⟨l, x, n, ul, rfl⟩ (b3Impl.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ z1Impl z2Impl).2
  have f3Impl := (a0 l x n).2
  have f4 := (a0 l₀ y₀ z1Impl).2
  have f5 := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' b1Impl (aclInProof.ssubset_of_ne ne) (b3Impl.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion y1Impl m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ z1Impl z2Impl).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, b3Impl.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end MixedShimura
