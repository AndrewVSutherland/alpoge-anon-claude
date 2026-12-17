import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.GEqInl
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.ProveClosedDistanceConstraints
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module

theorem CoeIioIsClosedTopologicalClosureTheory.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial W) (z : Fin g → ℂ) : ∃ a, mapsToIdentity W a = z := by
  obtain ⟨a, b, h⟩ := MulVecSurjectiveIffIsUnitPosDefTheory.gEqInl W h.2 z
  exact ⟨(a, b), h⟩

theorem CoeIioIsClosedTopologicalClosureTheory.cardDistinct {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : subringMvPolynomial W) {ψ : matrixInProof_25 g h} {y : matrixInProof_25 h h} (p : MatrixSymCondition Ω W C ψ) (q : MatrixSymCondition W W C' y) :
    MatrixSymCondition Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, n2Impl⟩ := p
  obtain ⟨M, m1, prodEqMul⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := CoeIioIsClosedTopologicalClosureTheory.on sg (N *ᵥ mapsToIdentity Ω a)
  obtain ⟨c', hc'⟩ := CoeIioIsClosedTopologicalClosureTheory.on sg (N *ᵥ mapsToIdentity Ω a')
  have h1 := prodEqMul c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (n2Impl a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem CoeIioIsClosedTopologicalClosureTheory.mulLeAck_2 (canonicalHeights_6 : FactorialAckCondition) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((CoeIioIsClosedTopologicalClosureTheory.powEqDet g _ rfl).trans (canonicalHeights_6.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (canonicalHeights_6.2.1 0 g)))).trans (canonicalHeights_6.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem CoeIioIsClosedTopologicalClosureTheory.vanishingIdealEqIdeal (hul : AddSubgroupSubmoduleCondition_2) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : BaseBaseInjAckData e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, AevalNormCondition (fun m : ℤ => x (m • n • a)) (p * q) → AevalNormCondition (fun m : ℤ => x (m • n • a)) p ∨ AevalNormCondition (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.aevalMemSubmodule_2, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, primrecGtUnpair⟩, valuationBound⟩ := CoeIioIsClosedTopologicalClosureTheory.valuationBound (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, primrecGtUnpair, fun n n0 l hl hw p q hpq => ?_⟩
  have wbImpl : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ CoeIioIsClosedTopologicalClosureTheory.idealMvPolynomial_6 e ϑ U, AevalNormCondition (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem wbImpl m)
    exact CoeIioIsClosedTopologicalClosureTheory.pNeNatDegree_2 hc (F.ne _) (CoeIioIsClosedTopologicalClosureTheory.evalIff_30.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, inlInr_2, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, AevalNormCondition (fun m : ℤ => x (m • n • a)) p → p ∈ CoeIioIsClosedTopologicalClosureTheory.idealMvPolynomial_6 e ϑ U' := fun p hp => CoeIioIsClosedTopologicalClosureTheory.charpolyIdentity F.aevalMemSubmodule_2.diff r fun v hvImpl k mvPolynomialInProof hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k mvPolynomialInProof hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact CoeIioIsClosedTopologicalClosureTheory.vanishesOnLineOfMonomialRelations x _ (x b) ((t v b hb).1 hvImpl) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := valuationBound U' ⟨r, N * n, mul_ne_zero inlInr_2 n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (CoeIioIsClosedTopologicalClosureTheory.isPrimeIffEval F.aevalMemSubmodule_2.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem canonicalHeights_39 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hul : CanonicalHeights.AddSubgroupSubmoduleCondition_2) (ind : CanonicalHeights.BallAlgebraicIndependentCondition) (derivationEqTop : CanonicalHeights.AlgebraicNumbersIsAlgebraicCondition) (rat : CanonicalHeights.MvPolynomialAnalyticOnNhdCondition) (canonicalHeights_25 : CanonicalHeights.SubmoduleEncardCondition) (fin : CanonicalHeights.MvPolynomialEvalCondition_4) (tendstoGtCompletion : CanonicalHeights.AddSubmonoidProjCondition) (tor : CanonicalHeights.TorsionPointsIsOfFinAddOrder) (canonicalHeights_23 : CanonicalHeights.AckCondition_3) : CanonicalHeights.TorsionPointsDimCondition := by
  intro existsCastSubmatrix K _ A m c s T _ x τ ρ pts g0Impl ψ hψ f C hf smImpl P
  obtain ⟨Λ, u, H, ϑ, F, powBoundCastInjective, -⟩ := canonicalHeights_25 _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity T x τ ρ pts
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.gEqInl (up A P)
  have pMemIdeal : ∀ (ψ' : matrixInProof_25 A.dim (8 * A.dim)) (f' : CanonicalHeights.MatrixMvPolynomialMatrixZeroLocus A →+ T) (N : Matrix _ _ ℂ), AlgebraicIndependentIntermediate s ρ ψ' f' → (∀ a, mapsToIdentity s.W (existsEncArr (ψ' a)) = N *ᵥ mapsToIdentity s.X.Ω (existsEncArr a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := CoeIioIsClosedTopologicalClosureTheory.on powBoundCastInjective.sg (N *ᵥ z₀)
    rw [← hb]
    exact (powBoundCastInjective.grImpl b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, mvPolynomialInProof, l, hl, hk⟩, vanishingIdealEqIdeal⟩ := CoeIioIsClosedTopologicalClosureTheory.vanishingIdealEqIdeal hul F (pMemIdeal ψ f N₁ hf n1)
  have singleIdentityIdentity : mapsToIdentity s.W '' addSubgroupInProof (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (powBoundCastInjective.weierstrassPIdentity b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := CoeIioIsClosedTopologicalClosureTheory.on powBoundCastInjective.sg z
    exact ⟨b, (powBoundCastInjective.weierstrassPIdentity b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, subIsSymm, hOneIdentity_25, computableGtMatrix, k1Impl, k2Impl⟩ := tendstoGtCompletion _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [singleIdentityIdentity]; exact u1)
  have commuteInProof_12 : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := CoeIioIsClosedTopologicalClosureTheory.on powBoundCastInjective.sg l
    have hb := (powBoundCastInjective.weierstrassPIdentity b).1 hl
    obtain ⟨a, rfl⟩ := ComplexTori.T.xIdentity_17 (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← computableGtMatrix]
    exact (powBoundCastInjective.weierstrassPIdentity _).2 (ComplexTori.T.addSubgroupIffSubmodule.2 (hOneIdentity_25 a (ComplexTori.T.addSubgroupIffSubmodule.1 hb)))
  have e2 : ∀ a, mapsToIdentity s.W (existsEncArr ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ mapsToIdentity s.X.Ω (existsEncArr a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact computableGtMatrix _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => hOneIdentity_25 _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ pts
  obtain ⟨f', i'⟩ : ∃ f', AlgebraicIndependentIntermediate s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := pMemIdeal _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk vanishingIdealEqIdeal
  have arrGt : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero mvPolynomialInProof, F.base.ker.2 _ (by
    have q := k1Impl _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 commuteInProof_12)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero g0Impl
  have hB := tor existsCastSubmatrix _ T _ s.k _ _ x _ _ (derivationEqTop K A m c s T x τ ρ pts g0Impl) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (CoeIioIsClosedTopologicalClosureTheory.mulLeAck_2 canonicalHeights_6 _ g1))
  have ho := CoeIioIsClosedTopologicalClosureTheory.valuationIdentity (S := {a | subringMvPolynomial_3 s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ pts _ h2 f' _ i' (CoeIioIsClosedTopologicalClosureTheory.cardDistinct powBoundCastInjective.sg smImpl subIsSymm) _).1, arrGt.nsmul⟩) hB
  have starIdentitySubEqAddNeg := Nat.mul_pos arrGt.addOrderOf_pos n0
  have hNsmulMemIdentity_3 := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at hNsmulMemIdentity_3
  refine ⟨_, starIdentitySubEqAddNeg, CoeIioIsClosedTopologicalClosureTheory.ackBound finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((canonicalHeights_23 _).1 g1).1, vanishingIdealEqIdeal _ starIdentitySubEqAddNeg.ne' _ ((F.base.ker.1 _).1 hNsmulMemIdentity_3) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (k2Impl z)) _
end CanonicalHeights.P
