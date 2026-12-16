import P.MixedShimuraVarieties.LieAlgebraLifts.SubMemSubmodule
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldLogHeightCondition_2
open PureShimura SubmoduleFinAttributeCandData Filter Topology Matrix MixedShimura.L
open SiegelModularVarieties (Pt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem subDepLinearMap {D E : Dt} {f : Fin D.n → Fin E.n} (h : MixedShimura.L.toLexInProof E D f) {u : MatrixMvPolynomialCondition E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.IntegralIdentityLogCondition (E.subDep u) u)
    (cm : E.FiniteDimensionalStarCondition u) : D.FiniteDimensionalStarCondition (u ∘ f) := by
  have differentiableOnIdentity : ∀ a ∈ (E.subDep u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.subDep u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.subDep (u ∘ f) ≤ (E.subDep u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [differentiableOnIdentity a p b q]; exact zero_mem _,
    submoduleIff_17.1 (PureShimura.L.submoduleIff_2.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact differentiableOnIdentity a (le p) b (le q)))⟩
theorem continuousAtIdentity (B : SubmoduleFinAttributeCandData g) : ∃ ψ : MatrixMvPolynomialCondition B.DsImpl.n ℝ → Pt g, ∀ τ ∈ SiegelModularVarieties.pNeEval g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : MatrixMvPolynomialCondition B.DsImpl.n ℝ → SiegelModularVarieties.matrixSymplecticGroup g ℝ, Continuous C ∧ ∀ τ ∈ SiegelModularVarieties.pNeEval g, C (B.π τ) = SiegelModularVarieties.ofRealIdentity τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • SiegelModularVarieties.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.singleIdentity_6.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, SiegelModularVarieties.ofRealIdentity, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c3Impl : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, SiegelModularVarieties.ofRealIdentity, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul c3Impl)).add ((k.continuousAt.comp c3Impl).const_smul Complex.I)
  exact this
section
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.C
theorem existsSubDep (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    ∃ V S, T = mvPolynomialEqAeval (rankLeMinpoly T) V S ∧ ∀ τ, SiegelModularVarieties.IntegralIdentityLogCondition (SiegelModularVarieties.subDep (rankLeMinpoly T)) τ → OptimalSubvarieties.IntegralIdentityLogCondition (OptimalSubvarieties.subDep T) (mvPolynomialEqAeval τ V S) := by
  obtain ⟨v₀, s₀, subIsSymm, hw⟩ := (l.extInProof_23 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.extInProof_9 g r T h).2.2.2 _ (mulMembership_2 l v₀ subIsSymm)
  have pβ := mulMembership_2 l (-v₀) subIsSymm.neg
  have e := mul _ pβ
  rw [(((l.extInProof_10 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show mulMembership (1 * 1) _ _ = mulMembership 1 (0 : subringInProof_9 g r ℚ) 0 by simp [OptimalSubvarieties.bkImpl],
    ((l.extInProof_10 g r).1 ℚ).2.1, ((G.f.coeffX _).2.2.1 T).1] at e
  generalize castToBlocks (mulMembership 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.extInProof_3 g r).2.2 T₁ m₁).1
  obtain ⟨triImpl, -, eq, -⟩ := (l.extInProof_23 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.extInProof_23 g r T₁ m₁).2.1 _ _ _ triImpl).1.1 (eq hw ▸ am)
  have up := (subDepIdentity_2 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, mulOneSubring, -⟩ := (l.extInProof_8 g r).1 T₁ m₁
  rw [← e1, mulMembershipEqMorGt G l _ subIsSymm.neg (τ := rankLeMinpoly T₁) m₁.2 _ mulOneSubring] at e
  have etaleLam : rankLeMinpoly T = rankLeMinpoly T₁ := (congrArg rankLeMinpoly e).trans (subIsSymmEq _ _ _)
  rw [etaleLam]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, e3Impl, -⟩ := (l.extInProof_8 g r).2.1 τ hτ.1 (morGt T₁) _ mulOneSubring
  rw [← mulMembershipEqMorGt G l _ subIsSymm.neg hτ.1 _ mulOneSubring]
  refine up _ (eq hw ▸ ((l.extInProof_23 g r _ m₂).2.1 _ _ _ triImpl).1.2 ?_)
  rw [subIsSymmEq, e2, e3Impl, (l.extInProof_23 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem subDepAddBound (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : ValuationConditionClosureCondition := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := continuousAtIdentity B
  obtain ⟨V, S, e, li⟩ := existsSubDep a.G a.l h.1.1
  have am : ∀ D : Dt, ∀ u ∈ D.X, D.IntegralIdentityLogCondition (D.subDep u) u := fun D u m => (y.addBound_3 D ⊥ u (submoduleMemBot m)).2.2.2.2.1
  have t0 : OptimalSubvarieties.rankLeMinpoly x.1 ∈ SiegelModularVarieties.pNeEval g := h.1.1.2
  let f : MatrixMvPolynomialCondition B.E.n ℝ → B.P r := fun u => (OptimalSubvarieties.mvPolynomialEqAeval (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.filterInProof_4 x) := Prod.ext (by simp only [f]; rwa [filterIdentity_4, (hψ _ t0).1]) (inrEqB _ _).symm
  have cf : ContinuousAt f (B.filterInProof_4 x) := ((a.l.extInProof_8 g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : MatrixMvPolynomialCondition B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : MatrixMvPolynomialCondition B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt filterIdentity_4).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.lieClosure B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, primrecGtUnpair, rfl⟩ := uIdentity_2 B.e u
  obtain ⟨m1, prodEqMul⟩ := (B.prodIdentity_2.2.1 _ _).1 hu.1
  have c1 := subDepLinearMap (inlInProof_17 B.prodIdentity_2) (by rwa [inlEqA]) (am _ _ hu.1) cm
  have c2 := subDepLinearMap (inrInProof_5 B.prodIdentity_2) (by rwa [inrEqB]) (am _ _ hu.1) cm
  rw [inlEqA] at c1
  rw [inrEqB] at c2
  have a0 := ((a.G.f.conjInProof_18 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.singleIdentity_6).2 _ t0
  have w := submoduleIff_17.1 (PureShimura.L.submoduleIff_2.2 ((inlInProof_17 B.prodIdentity_2).subDep (y := B.filterInProof_4 x) (filterIdentity_4 (x := x) ▸ comapMembership h.1.1)) hu.2)
  rw [Pi.sub_comp, filterIdentity_4, inlEqA, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have analyticAtGtPolynomial := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.subDepLeU a.l) h.1.2.1
  have am' := ((a.l.extInProof_3 g r).2.2 _ analyticAtGtPolynomial.1).1
  have subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := minpolyIdentityIdentity_2 (B := B) a d ((lieInProof_15 a subIsSymm analyticAtGtPolynomial.1).inlEqMvPolynomial a.l)
  rw [lieEqSubDep_2 a d subIsSymm analyticAtGtPolynomial.1, OptimalSubvarieties.C.subIsSymmEq] at nm
  have q := ((y.dimInProof_3 _ ⊥ _ (submoduleMemBot m1)).2.1 _ nm.1 (submoduleSubmoduleInclusion bot_le)).2 ((((y.lieClosure _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, inlEqA, inrEqB, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, primrecGtUnpair) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.conjInProof_28 g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.submoduleSubmoduleIff.2 ((am'.submoduleSubmoduleIff.1 hT.1).up (analyticAtGtPolynomial.subDepLeU a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_left _ hT.1))).2
  rw [xEqZero_3, Submodule.mem_bot, sub_eq_zero] at k
  show AdelicGaloisAction.degreeOfEqMinpoly B.e (B.π (OptimalSubvarieties.rankLeMinpoly T)) primrecGtUnpair ∈ _
  rw [k]
  exact submoduleSubmoduleInclusion (show B.E.subDep (B.filterInProof_4 x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end MixedShimura.NumberFieldLogHeightCondition_2
