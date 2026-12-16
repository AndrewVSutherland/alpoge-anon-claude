import P.MixedShimuraVarieties.MixedCaseAssembly.IdealEqLog
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy
import P.SiegelModularVarieties.UniformizingMaps.BijSuperset

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData MvPolynomial Matrix
open SiegelModularVarieties.F (totalDegreeEqAeval ClosedImpl mvPolynomialIsHomogeneous_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {l : B.L r}

theorem normalizerIff (a : SubmoduleFrameSubalgebraEmbGraphData) {𝔩 : SiegelModularVarieties.Lie (g + r)} (p : ∀ A ∈ 𝔩, OptimalSubvarieties.LowLieCondition A) : ∃ 𝔮 : SiegelModularVarieties.Lie (g + r), (∀ A ∈ 𝔮, OptimalSubvarieties.LowLieCondition A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T ↔ OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.normalizerInProof a.l h, fun h => (((a.l.extInProof_3 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.subDepLeU a.l).trans inf_le_right)⟩⟩
theorem uniformPoints_17 (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) {x x₁ : B.P r} (n : SubSubmoduleCondition l x) (n₁ : SubSubmoduleCondition l x₁) : minpolyIdentity l x = minpolyIdentity l x₁ := by
  obtain ⟨𝔮, -, q1Impl, q2Impl, aMembership⟩ := normalizerIff a n.1.2.1
  obtain ⟨lieInProof_139, subInProof_23, -, s, -⟩ := a.l.hSLImpl g r _ l.1 ⊥ _ ((aMembership _).1 n₁.1) q1Impl q2Impl (botBound a _)
  obtain ⟨T, w1Impl, w2Impl, -⟩ := s.ex _ ((aMembership _).1 n.1)
  obtain ⟨T', submoduleExpSym, submoduleInProof_20, -⟩ := s.ex _ ((aMembership _).1 n₁.1)
  have e2 := (a.l.conjInProof_7 g r _ _ _ ⊥ _ _ _ s (botBound a _) ((aMembership _).1 n.1) w1Impl w2Impl).2.1
  have e4 := (a.l.conjInProof_7 g r _ _ _ ⊥ _ _ _ s (botBound a _) ((aMembership _).1 n₁.1) submoduleExpSym submoduleInProof_20).2.1
  have e5 := ((aMembership _).1 n.1).minpolyIdentityIdentity a.l ((aMembership _).1 n₁.1)
  have e6 := w2Impl.minpolyIdentityIdentity a.l submoduleInProof_20
  obtain ⟨c1, c2, -⟩ := minpolyIdentityIdentity_2 (B := B) a sumMemMap n.1
  obtain ⟨d1, d2, -⟩ := minpolyIdentityIdentity_2 (B := B) a sumMemMap n₁.1
  have c3Impl := minpolyIdentityBound_2 c1 d1.1
  have ofNatCond := minpolyIdentityBound_2 d1 c1.1
  have ofNatCond_2 := minpolyIdentityBound_2 (filterEqY a sumMemMap n).1 n₁.2.1
  have dvdRflAlg := minpolyIdentityBound_2 (filterEqY a sumMemMap n₁).1 n.2.1
  rw [L.minpolyIdentityIdentity a n.1.2.1, L.minpolyIdentityIdentity a n.1.2.1]; omega
theorem subIffSubmodule {E E₂ : Dt} {f f' : Fin E.n → Fin E₂.n} (i : L.toLexInProof E₂ E f) (i' : L.toLexInProof E₂ E f') {U : CoeffConstantZeroCondition E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ submoduleInProof_2 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U) ∧ z ∘ f' - z ∘ f ∈ submoduleInProof_2 U := by
  refine ⟨bkImpl f (idealEqLog E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.intermediateFieldGt (subInProof_122 le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [mulVecDotProductEq (b ∘ f)]
    simp only [subIdentity, sub_mulVec, mulVec_sub]; abel
  · rw [submoduleIdentity_4, Submodule.mem_inf, submoduleIff_17, submoduleIff_29]
    simp only [toRMemSubmodule]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem mvPolynomialDistinct_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (y₀ : SubgroupZModSpanIdentityDerivation) (rel : InfinitePlaceSubfieldCondition) : InfinitePlaceBaseCondition fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((OptimalSubvarieties.elimAddCases g r M × κ) ⊕ OptimalSubvarieties.elimAddCases g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, intermediateFieldIdentity (OptimalSubvarieties.co M) θ p c₀ ≠ 0 →
      intermediateFieldIdentity (OptimalSubvarieties.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ p) (totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, SubSubmoduleCondition l y ∧ p ∈ fixedFieldMemIcc M {y} ∧ q ∈ fixedFieldMemIcc M (submoduleSubmodule l y)) := fun g =>
  OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (rel g) (a.b.conjInProof_8 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, SubSubmoduleCondition l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, q1Impl, q2Impl, aMembership⟩ := normalizerIff a n₁.1.2.1
  obtain ⟨𝔥, hLowIff⟩ := (a.l.lieCondition g r g r).2.2.2 _ l.1 𝔮 q0 q1Impl q2Impl le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := subIffSubmodule (inlInProof_17 h₂) (inrInProof_5 h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (hLowIff Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (hLowIff _).2 ⟨Z, Z', rfl, a1.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion (botBound a _) _ z),
        a2.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion (botBound a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (OptimalSubvarieties.integralBoundBound_2 (botBound a _) z'.2) a3.2) (OptimalSubvarieties.integralBoundBound_2 (botBound a _) z.2)
  have mapDomainEqDegree : ∀ z z', KeepKeepData B B e₂ 𝔥 G z z' ↔ SubSubmoduleCondition l z ∧ z' ∈ submoduleSubmodule l z := fun z z' => by
    have q3Impl := g2 (AdelicGaloisAction.degreeOfEqMinpoly e₂ (B.filterInProof_4 z) (B.filterInProof_4 z'))
    rw [inlEqA, inrEqB] at q3Impl
    refine ⟨fun ⟨c1, c2, _, c3Impl⟩ => ?_, fun w => ⟨(hLowIff _).2 ⟨_, _, rfl, (aMembership _).1 w.1.1,
      ((aMembership _).1 w.1.1).submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion q1Impl _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, q3Impl.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (hLowIff _).1 c1
    obtain ⟨rfl, rfl⟩ := sIdentity_15 e
    obtain ⟨m1, prodEqMul⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(aMembership _).2 a1, m1, n₁.2.2.1, (q3Impl.1 c3Impl).1⟩, a3, prodEqMul, (q3Impl.1 c3Impl).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let primrecGtEncode := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have ez : ∀ p, intermediateFieldIdentity (OptimalSubvarieties.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ p) (primrecGtEncode i) = s * intermediateFieldIdentity 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ p ∘ (·, c₀.2) = (OptimalSubvarieties.co M p.1 c₀.1)⁻¹ • OptimalSubvarieties.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), PureShimura.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, hEvalIffBind⟩ := PureShimura.G.evalIff_12 ((fun F => bind₁ (fun i => rename Sum.inl (primrecGtEncode i.1) * rename Sum.inr (primrecGtEncode i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (hEvalIffBind _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := ez p p0
    obtain ⟨s', s1, e'⟩ := ez q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [OptimalSubvarieties.evalIdentity_8, map_mul, PureShimura.G.aevalEqEval, PureShimura.G.evalIdentity_48, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (PureShimura.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, mapDomainEqDegree]
    refine ⟨fun ⟨_, z, c1, z', c2, c3Impl, ofNatCond⟩ => ?_, fun ⟨y, c1, c2, c3Impl⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, c3Impl, d1, lieSubset (Set.singleton_subset_iff.2 ofNatCond) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 (xMembership_6 c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := xMembership_5 a (fun z u => xMembership_6 u.1.1 u.2.1) c3Impl
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end MixedShimura.G
