import P.SiegelModularVarieties.ThetaCharacteristicMaps.LieMulNonsingInv
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem frameInProof.matrixMembership (F : frameInProof) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    MorGtSubmoduleCondition c a → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 a → TotalDegreeCondition 𝔮 N → ∃ (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ Bd ((N + 2) ^ e : ℕ) v₀ ∧ SubmoduleSpanCondition 𝔥.toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, coeffMembership A' = A) ∧ (∀ b ∈ B, ∃ S, analyticAtIdentity 0 0 b S ∈ 𝔮) ∧
      ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T) ∧ morGt T - matrixInProof_23 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrix_6 ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, q1Impl, q2Impl, s1, v1, -, cjImpl, w1Impl, w2Impl, hValueNeZero_39, p1', -⟩ := ms 𝔮 a N red (F.inlEqMvPolynomial ad) sz
  obtain ⟨p, d, A0Impl, powerSeries⟩ := F.g0Impl ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T) => (((F.modelInProof_3 g r _ (F.modelInProof_3 g r _ p).1).2.2.2 _ _ (nonsingInvNonsingInvMulAssoc d cjImpl)).2.2 T h.1).2.1 h
  obtain ⟨triImpl, le, eq, -⟩ := (lieInProof_5 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w1Impl
  have mem : ∀ A ∈ valuationBound_7 𝔩, ∀ v ∈ valuationEqOne_3 𝔩, _ ∈ 𝔮 := fun A hA v hvImpl => A0Impl A v 0 (triImpl.1 A hA) ▸
    (cjImpl _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ triImpl).1 _).2 ⟨0, fun _ => rfl, A, hA, v, hvImpl, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, q1Impl, q2Impl, valuationLePow_6.2 (by exact_mod_cast v1), hValueNeZero_39, p1', triImpl.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.coeffMembershipEqB _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, t3Impl, univPiFinset⟩ := powerSeries T h.1
    have := ((lieInProof_5 g r _ t1).2.1 _ _ _ triImpl).1.1 ((congrArg (OptimalSubvarieties.IntegralIdentityLogCondition · _) (eq (w2Impl ad))).mp (tr T h))
    rw [t3Impl, univPiFinset] at this
    exact ⟨this.1, this.2.1⟩

theorem univInProof_3 {T : Pt (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {ε : matrixSymplecticGroup g ℚ} {e : matrixSymplecticGroup g ℤ}
    {v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (q1Impl : 0 < q₁) (K0 : 0 < K) (be : Bd K e) (bv : Bd K v₀)
    (he : derivationInProof e = (q₁ : ℚ) • ε) (s1 : SubmoduleSpanCondition 𝔥.toSubmodule K) (s2 : SubmoduleSpanCondition B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (e3Impl : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (matrixInProof_89 ε)) (sk : MatrixMatrixCondition 𝔨) (boundedDegreeRename_2 : ∀ b ∈ B, analyticAtIdentity 0 0 (ε * b) 0 ∈ lieInProof_2 (subInProof_28 r) T)
    (matrixIdentityEqToP : matrixInProof_23 ℝ ε * ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔨) (hvImpl : morGt T - matrixInProof_23 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrix_6 ℝ B)
    (w1Impl : SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T) ⊆ SiegelModularVarieties.submoduleSubmodule (SiegelModularVarieties.subDep (rankLeMinpoly T)) (rankLeMinpoly T)) (w2Impl : ∃ τ' ∈ SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T), τ' ≠ rankLeMinpoly T) :
    CutOutInWeightImpl (q₁ * q * ((Fintype.card (idealMvPowerSeries_2 g) + 1) * (K * K))) T := by
  have k1Impl : Fintype.card (idealMvPowerSeries_2 g) * (K * K) ≤ (Fintype.card (idealMvPowerSeries_2 g) + 1) * (K * K) := by gcongr; omega
  have k2Impl : K ≤ (Fintype.card (idealMvPowerSeries_2 g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (idealMvPowerSeries_2 g) + 1) * (K * K) = Q at *
  have LatticeSubmoduleCondition : 0 < Q := by omega
  have k3 : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have k4 : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ q1Impl
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), Bd L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      Bd (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : derivationInProof (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [derivationInProof, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : OptimalSubvarieties.subringInProof_9 g r ℚ) : OptimalSubvarieties.subringInProof_9 g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = derivationInProof e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have b1Impl := bs (q * Q) K e be k4 (k2Impl.trans k3)
  have b2Impl := bs Q Q (e * v₀) (xLePow (cardInProof_3 be bv) (by exact_mod_cast k1Impl)) k3 k3
  have t1 := mulVecLinInProof_5 q1Impl he be s1 (k1Impl.trans k3)
  have t2 := mulVecLinInProof_5 q1Impl he be s2 (k1Impl.trans k3)
  have inlInr_2 : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (derivationInProof (g := g)) := Matrix.map_injective Int.cast_injective
  have hJImpl : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
  have hR : toR (derivationInProof E) = (N : ℝ) • matrixInProof_23 ℝ ε := by rw [hE]; exact (matrixIdentity_131 _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (matrixInProof_89 ε), V, inlInr_2, inj ?_, inj ?_, b1Impl, b2Impl, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, w1Impl, w2Impl⟩
  · rw [GaloisOrbitLemmas.G.mulIdentity_12, ← Nat.cast_smul_eq_nsmul ℤ, show derivationInProof ((N : ℤ) • E) = (N : ℚ) • derivationInProof E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [GaloisOrbitLemmas.G.mulIdentity_12, GaloisOrbitLemmas.G.mulIdentity_12, show derivationInProof Eᵀ = (derivationInProof E)ᵀ from rfl, hE, hJImpl, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, e3Impl A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, boundedDegreeRename_2 b h⟩
    change derivationInProof E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ matrixIdentityEqToP
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = matrixInProof_23 ℝ (V.map Int.cast) by ext; simp, hV, matrixIdentity_131, matrixIdentity_79, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (vMembership_3 (matrixInProof_89 (matrixInProof_23 ℝ ε)) _ (fun b h => ?_) _ hvImpl)
    change matrixInProof_23 ℝ ε * matrixInProof_23 ℝ b ∈ _
    rw [← matrixIdentity_79]; exact submoduleMatrixMembership ⟨b, h, rfl⟩
theorem submoduleSpanMono_4 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : SubmoduleSpanCondition U N) (hN : N ≤ N') : SubmoduleSpanCondition U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem powBoundInProof_29 (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem existsCastMatrixCoeffMembership_2 (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (evalIdentity_55 : LieIntegralBoundCondition_2) (cardFactorial_4 : SubmoduleSpanCondition_6) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (R : G) (N : ℕ), MemBaseVarCoeffMembershipData ρ π 𝒯 →
    (castMatrix ℚ (ρ true R) - 1) * (castMatrix ℚ (ρ true R) - 1) = 0 → SubringIsHomogeneousOneData (castMatrix ℚ (ρ true R) - 1) → coeffMembership (castMatrix ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, MorGtSubmoduleCondition c₀ (a j)) → TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) N → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T)) → ∀ s ∈ 𝒯,
    (∀ γ, castMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ closedBallMembership (subInProof_28 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeightImpl N' (s true) := by
  obtain ⟨c₁, continuousLinearMapProj⟩ := F.continuousLinearMapProj evalIdentity_55 g r hc
  obtain ⟨c₂, matrixMembership⟩ := F.matrixMembership lieInProof_5 ms g r hc
  obtain ⟨c₃, hDerivationIdentityCardFactorial_2⟩ := derivationIdentity_67 F.l1 cardFactorial_4 g
  obtain ⟨c₄, valuationIdentity_7⟩ := cEqPow (Fintype.card (idealMvPowerSeries_2 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 addBound a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := continuousLinearMapProj a N red sz
  have aMembership : ∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (lieIff.1 (powMemAddSubmonoid hA)).2, integralBoundLeLinearMap z2Impl (finCasesExacts T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, q1Impl, bv, s1, s2, hb, h1, h2, h3⟩ := matrixMembership 𝔮 _ _ (red true) (aMembership a ha) z1Impl
  have analyticAtGtPolynomial : ∀ γ δ, castMatrixMatrix ℚ (ρ true γ) (castMatrix ℚ (ρ true δ) - 1) = castMatrix ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [castMatrixIdentity_5, map_mul, map_mul, map_inv]
  have existsIsUnitFactorial_2 : ∀ δ, coeffMembership (castMatrix ℚ (ρ true δ) - 1) = castMatrix ℚ (π true δ) - 1 := fun δ => by
    rw [coeffMembershipIdentity_3, coeffMembershipEqOne, castMatrix, castMatrix, (D.baseVarInProof_4 true δ).2]; rfl
  have mulIdentity_5 : ∀ γ, ConeCondition 0 (castMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => analyticAtGtPolynomial γ R ▸ ConeCondition.AdImpl
    ⟨r2, by rw [sub_mul, castMatrixIdentity_4 (D.baseVarInProof_4 true R).1]; simp⟩ (D.baseVarInProof_4 true γ).1
  have x2Impl : ∀ γ, (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← existsIsUnitFactorial_2, ← coeffMembershipIdentity_4 (mulIdentity_5 γ) (mulIdentity_5 γ), ← analyticAtGtPolynomial, ← mulIdentity_98, r1, valueEqZero_325]; rfl
  have hCastMatrixIdentity_3 : ∀ γ, (castMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) * (castMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← matrixEqCastMatrix_3, ← matrixIdentity_79, x2Impl, matrixEqZero_18]
  have xs : ∀ γ, SubringIsHomogeneousOneData (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.coeffMembershipIdentity_6 (mulIdentity_5 γ)
    rwa [existsIsUnitFactorial_2] at h
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := toSubmoduleEqSubmodule D.pure R x2Impl xs
  have matrixMvPolynomial : ∀ T ∈ 𝒯, ofRealIdentity (rankLeMinpoly (T true)) ∈ submoduleInProof_2 (SiegelModularVarieties.subDep (rankLeMinpoly (a true))) := fun T h =>
    xMemSubmodule_4 (integralBoundLeLinearMap (le_sup_left.trans (F.lieBound_2 logLeMul (m a ha _) subInProof_68)) (finCasesExacts T (m T h) (ad T h))) (F.coeffMembershipEqMatrix (m T h _))
  have ja : ∀ δ, castMatrixMatrix ℝ (π true δ) (ofRealIdentity (rankLeMinpoly (a true))) ∈ submoduleInProof_2 (SiegelModularVarieties.subDep (rankLeMinpoly (a true))) := fun δ => by
    have := matrixMvPolynomial _ (D.adjoinLeSubmodule δ a ha)
    rwa [F.actIdentity_3 (m a ha _) (D.baseVarInProof_4 true δ).1 (D.baseVarInProof_4 true δ).2, (toRIdentity F.l2Impl _ (τ := rankLeMinpoly _) (m a ha _).2).2] at this
  have sumLeMul : SiegelModularVarieties.SubSubmoduleCondition 𝒰 (rankLeMinpoly (a true)) := primrecGtUnpair _ ⟨a, ha, rfl⟩
  have evalEqOne : SiegelModularVarieties.SubSubmoduleCondition 𝒰 (rankLeMinpoly (s true)) := primrecGtUnpair _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, k1Impl, k2Impl, e3Impl, e4, hk, sk, matrixIdentityEqToP, w1Impl⟩ := mulEqToSubmodule F.l1 logLeMul addBound_3 dimInProof_3 u1 (by rintro _ ⟨γ, rfl⟩; exact x2Impl γ) sumLeMul evalEqOne
    (by rintro _ ⟨γ, rfl⟩
        refine idealEqLog logLeMul sumLeMul.1 (addSubgroupMembership_6 ?_)
        rw [matrixEqCastMatrix_3, (mulMemOfReal (hCastMatrixIdentity_3 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.coeffMembershipMemSubDep logLeMul (m s hs _) submoduleSpanInduction_2 (nu γ); rwa [existsIsUnitFactorial_2] at this) (matrixMvPolynomial s hs) (h3 _ (aMembership a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.coeffMembershipMemSubDep logLeMul (m a ha _) subInProof_68 (powMemAddSubmonoid x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := hDerivationIdentityCardFactorial_2 𝔥 _ _ ε (h3 _ (aMembership a ha)).1 (submoduleSpanMono_4 s1 (powBoundInProof_29 N c₁ c₂)) E.idem E.adj e3Impl e4
  have K1 := powBoundInProof_29 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have subgroupInProof_7 := (powBoundInProof_29 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have IntermediateFieldSubgroupEquiv := valuationIdentity_7 N
  rw [pow_mul] at IntermediateFieldSubgroupEquiv
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 subgroupInProof_7 IntermediateFieldSubgroupEquiv K0
  refine ⟨_, le_trans ?_ IntermediateFieldSubgroupEquiv, univInProof_3 q0 p0 K0 (xLePow be (Nat.cast_le.2 K2)) (xLePow bv (Nat.cast_le.2 subgroupInProof_7)) he
    (submoduleSpanMono_4 s1 subgroupInProof_7) (submoduleSpanMono_4 s2 subgroupInProof_7) E.idem E.adj e3Impl hb hk sk (fun b h => ?_) matrixIdentityEqToP (h3 _ (aMembership s hs)).2 w1Impl ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (q1Impl.trans subgroupInProof_7))).trans_eq (by ring)
  · obtain ⟨b₁, y1Impl, y2⟩ := mulEqSubring F.l1 sumLeMul (fun x hx => hb x (k1Impl hx))
      (fun w hw => submoduleMatrixMembership_3 (U := 𝔥.toSubmodule) hb _ (h3 _ (aMembership a ha)).1.2.2 _ (submoduleMatrixMembership hw)) b h
    have hRLeY := E.kill _ (matrixInProof_23 ℝ (b - b₁)) fun x hx => by rw [← matrixIdentity_79, y2 x hx, matrixEqZero_18]
    have maxInProof : matrixInProof_23 ℝ ε * matrixInProof_23 ℝ b₁ - matrixInProof_23 ℝ b₁ = 0 := matrixMemV (matrixInProof_89 (matrixInProof_23 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change matrixInProof_23 ℝ ε * matrixInProof_23 ℝ (x * w) - matrixInProof_23 ℝ (x * w) = 0
      rw [matrixIdentity_79, ← Matrix.mul_assoc, E.unit (matrixInProof_23 ℝ x) (toRMemSubmodule_2 hx), sub_self]) b₁ y1Impl
    rw [matrixIdentity_100, Matrix.mul_sub, sub_eq_zero.1 maxInProof, ← matrixIdentity_79, sub_eq_zero] at hRLeY
    rw [injectiveMatrix_2 hRLeY]
    have z0 : analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 = 0 := by simpa using (F.addIdentity_129 (-1) 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 0 0).symm
    let f : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ := ⟨⟨fun v => analyticAtIdentity 0 0 v 0, fun v v' => by
      simpa using (F.addIdentity_129 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.addIdentity_129 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (lieInProof_2 (subInProof_28 r) (s true)).toSubmodule.comap f)).2 ?_ y1Impl
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (lieInProof_2 (subInProof_28 r) (s true)).toSubmodule.comap (f ∘ₗ matrixInProof_60 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.lieMembership (m a ha _) (powMemAddSubmonoid t1)
    have notBallCountable := existsTop_2 F D submoduleSpanInduction_2 hs a ha
    have t3Impl := neg_mem (normalizerIffMul_2.1 (sup_le ((F.subDepIff notBallCountable.1 notBallCountable.2.1).1 notBallCountable) (botBound _) t2) _ fun δ => by
      rw [analyticAtGtPolynomial δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, univPiFinset⟩ := F.coeffMembershipIdentity_6 (mulIdentity_5 γ)
    rw [map_one, xIdentity_13, neg_sub, univPiFinset, existsIsUnitFactorial_2, F.mulEqAdd_4 _ _ _ _ _ _ (xs γ) filterUpwardsEventuallyGeAtTopGt] at t3Impl
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at t3Impl
    obtain ⟨_, ltOfLeOfNeSubAddCancel⟩ := F.lieMembership (m s hs _) t3Impl
    exact F.lieMembership_2 (m s hs _) ltOfLeOfNeSubAddCancel
  · obtain ⟨y1Impl, y2⟩ := toRIdentity F.l2Impl (π true (1 * R * 1⁻¹)) evalEqOne.1
    have hRLeY : castMatrix ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ submoduleInProof_2 𝒰 := matrixEqCastMatrix_3 (K := ℝ) _ ▸ toRMemSubmodule_2 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have maxInProof := neg_mem (submoduleMembership_17 evalEqOne.2.2 _ hRLeY)
    rw [neg_sub] at maxInProof
    refine ⟨_, ⟨y1Impl, submoduleBound k2Impl (addSubgroupMembership_6 ?_)⟩, fun h => addBound ?_⟩
    · rw [y2, (mulMemOfReal (hCastMatrixIdentity_3 1) _).2]
      exact add_mem (nsmul_mem maxInProof 2) (submoduleMembership_28 (fun _ a _ b => wMembership a b) _ hRLeY _ maxInProof)
    · rw [h, castMatrixMatrix] at y2
      have ofRealInv := (zIdentity_24 F.l1 evalEqOne.1 (z := castMatrix ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := castMatrixEqOne_2 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize castMatrix ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize castMatrix ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * ofRealIdentity (rankLeMinpoly (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (submoduleInProof_147 logLeMul evalEqOne.2.1 hRLeY), neg_mul, mul_assoc (J (Fin g) ℝ), hCastMatrixIdentity_3]; simp)
      rw [← matrixEqCastMatrix_3, ← matrixEqZero_18] at ofRealInv
      rw [existsIsUnitFactorial_2]; simpa using injectiveMatrix_2 ofRealInv

theorem redAddBound (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (red : SubmoduleIsHomogeneousCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (evalIdentity_55 : LieIntegralBoundCondition_2) (cardFactorial_4 : SubmoduleSpanCondition_6) : CoeffMembershipCondition :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := existsCastMatrixCoeffMembership_2 F logLeMul addBound_3 dimInProof_3 lieInProof_5 ms evalIdentity_55 cardFactorial_4 g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 addBound a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.maxLeMaxRightMap g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.idealEqK D hα
  obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct hα
  have c := F.derivationArithmeticAction (𝔲 := ⊥) (F.fromRowsEq (D.mem a ha)).1 d1
  rw [mulLePow a (D.mem a ha)] at c
  have e : ∀ x : submoduleAddSubmonoid (g + r), derivationInProof (x.1 - 1) = castMatrix ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have mulIdentity_5 : ConeCondition 0 (castMatrix ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, castMatrixIdentity_4 (D.baseVarInProof_4 true R).1]; simp⟩
  obtain ⟨N', n1, n2Impl⟩ := e0 G _ π' _ R N D' (by
      rw [mulIdentity_186, ← castMatrixIdentity_5, ← mulIdentity_98, ← e, ← GaloisOrbitLemmas.G.mulIdentity_12, r1, show derivationInProof 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        valueEqZero_325]) (by rw [mulIdentity_186, ← castMatrixIdentity_5]; exact transposeTransposeMul _ _ mulIdentity_5.1) (fun h => addBound (by
      obtain ⟨α₀, e0⟩ := F.coeffMembershipIdentity_12 (hα true)
      rw [mulIdentity_186, ← castMatrixIdentity_5, coeffMembershipIdentity_8 mulIdentity_5 (hα true) e0] at h
      have := congrArg (castMatrixMatrix ℚ α₀⁻¹) h
      rw [xIdentity_18, valueEqZero_325, ← e] at this
      rw [← sub_eq_zero, ← coeffMembershipEqOne (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.algebraicIndependentEqZero d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.IntegralIdentityLogCondition _) (mulLePow P (D.mem P hP))).mp (((F.algebraicIndependentEqZero d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [mulIdentity_186, ← castMatrixIdentity_5]
      refine (iffDerivationCastMatrix (F.derivationArithmeticAction (D.mem s hs true) (hα true)) _).1 (F.aMembership_17 (D.mem s hs true) submoduleSpanInduction_2
        (aevalIff_7.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← castMatrixIdentity_5]; exact mulIdentity_5.AdImpl (D.baseVarInProof_4 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, n2Impl⟩

end OptimalSubvarieties.ThetaGaloisOrbits.G
