import P.SiegelModularVarieties.ThetaCharacteristicMaps.MkIffHT
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def subInProof_131 (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = bkImpl b b'}
def subringSubalgebra (R : Type) [Field R] : OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun _ _ _ => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [bkImpl, smul_sub]) (fun _ _ _ => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [bkImpl, smul_sub]
theorem smulSubSubringEq (c : ℚ) (p q : OptimalSubvarieties.subringInProof_9 g r ℚ) : bkImpl (c • p) q = c • bkImpl p q := by simp [bkImpl, smul_sub]
theorem smulSubSubringEq_2 (c : ℚ) (p q : OptimalSubvarieties.subringInProof_9 g r ℚ) : bkImpl p (c • q) = c • bkImpl p q := by simp [bkImpl, smul_sub]
theorem valueEqZero_1347 (p : OptimalSubvarieties.subringInProof_9 g r ℚ) : bkImpl p 0 = 0 := by simp [bkImpl]
theorem IBImpl.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : IBImpl (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    IBImpl (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem kMembership_20 {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : SubmoduleSpanCondition U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, IBImpl N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem frameInProof.aMemSubmodule_6 (F : frameInProof) {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} (triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B)) {V : OptimalSubvarieties.subringInProof_9 g r ℚ}
    {N P : ℕ} (inlInr_2 : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (idealMvPowerSeries_2 g) ≤ P) (hN : 2 * N * N ≤ P) (hV : IBImpl (P ^ 1) V)
    (s1 : SubmoduleSpanCondition 𝔨.toSubmodule N) (s2 : SubmoduleSpanCondition B N) {𝔫 : Lie (g + r)}
    (c : SiegelModularVarieties.numberFieldHeight (mulMembership 1 ((N : ℚ)⁻¹ • V) 0) (OptimalSubvarieties.mk false 𝔨 B (subInProof_131 B)) 𝔫) : SubmoduleSpanCondition 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, A0Impl, -⟩ := F.g0Impl ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize mulMembership 1 ((N : ℚ)⁻¹ • V) 0 = α at c d A0Impl
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (matrixSymplecticGroup g ℚ × OptimalSubvarieties.subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * analyticAtIdentity 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ IBImpl (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.subringSubalgebra_2 g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have submoduleMatrix : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ inlInr_2).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have mvPolynomialSubring : ∀ (t : ℚ) a (v : OptimalSubvarieties.subringInProof_9 g r ℚ) S, t • analyticAtIdentity 0 a v S = analyticAtIdentity 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.subringSubalgebra_2 g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ subInProof_131 B, ∀ t : ℚ, t ≠ 0 → IBImpl (P ^ 9) (t • a) →
      IBImpl (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : OptimalSubvarieties.subringInProof_9 g r ℚ) : OptimalSubvarieties.subringInProof_9 g r ℚ)) → IBImpl (P ^ 9) (t • (S + bkImpl ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • bkImpl ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : OptimalSubvarieties.subringInProof_9 g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v hvImpl S hS t t0 i1Impl i2Impl i3Impl => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff triImpl _).2 ⟨a, ha, v, hvImpl, S, hS, rfl⟩)),
        (IBImpl.analyticAtIdentity hP hn i1Impl i2Impl i3Impl).eq hP (by omega) (by rw [A0Impl a v S (triImpl.1 a ha), mvPolynomialSubring])⟩))
  have k1Impl : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := kMembership_20 s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).existsCharZeroIsAlgClosed.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).bkImpl hP hn (i.mul hn hV)).existsCharZeroIsAlgClosed.eq hP (by omega) (by
        rw [Matrix.mul_smul, valueEqZero_1347, smulSubSubringEq, smulSubSubringEq_2]; match_scalars; field_simp))
  have k2Impl : ∀ v ∈ B, (0, v, 0) ∈ K := kMembership_20 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v hvImpl i =>
    have i := i.up h1
    gen 0 (zero_mem _) v hvImpl 0 (zero_mem _) N submoduleMatrix (by rw [smul_zero]; exact matrixInProof_295)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.bkImpl hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, valueEqZero_1347, smulSubSubringEq]; match_scalars; field_simp))
  have k3 : ∀ S ∈ subInProof_131 B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact kMembership_20 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (subringSubalgebra ℚ).flip b') K (fun b hb i =>
        kMembership_20 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ subringSubalgebra ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (bkImpl b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact matrixInProof_295) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact matrixInProof_295)
            (((i.up h1).bkImpl hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, valueEqZero_1347]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, hvImpl, S, hS, e⟩ := (F.mk_iff triImpl _).1 ((nonsingInvNonsingInvMulAssoc d c A).1 hA)
  have k := add_mem (add_mem (k1Impl a ha) (k2Impl v hvImpl)) (k3 S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem frameInProof.unfoldTransposeMul (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (lieInProof_5 : IsSymmSubDepCondition) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) {𝔲 : Sub r} (u : IsSymmSubCondition 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} (triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B)) {ε : matrixSymplecticGroup g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (k1Impl : ∀ Y ∈ submoduleInProof_2 𝔨, ε * Y = Y) (k2Impl : ∀ b ∈ submoduleMatrix_6 ℝ B, ε * b = b) (k3 : ∀ b ∈ B, analyticAtIdentity 0 0 b 0 ∈ lieInProof_2 (subInProof_28 r) T)
    (matrixIdentityEqToP : ε * ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔨) (hvImpl : ε * morGt T ∈ submoduleMatrix_6 ℝ B) (w1Impl : SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T) ⊆ SiegelModularVarieties.submoduleSubmodule (SiegelModularVarieties.subDep (rankLeMinpoly T)) (rankLeMinpoly T))
    (w2Impl : ∃ τ' ∈ SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T), τ' ≠ rankLeMinpoly T) : SubmoduleSubmoduleLieCondition_4 𝔲 (OptimalSubvarieties.mk false 𝔨 B (subInProof_131 B)) T := by
  have cm : ∀ Y, SubringIsHomogeneousOneData Y → SubringIsHomogeneousOneData (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold SubringIsHomogeneousOneData at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have subringInProof_20 := cm _ ((F.l1 g).1 (rankLeMinpoly T) h.2).2.1 (submoduleInProof_147 logLeMul triImpl.1 matrixIdentityEqToP)
  have k4 : ∀ Y ∈ submoduleInProof_2 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (submoduleInProof_147 logLeMul triImpl.1 hY) ((k1Impl Y hY).symm ▸ submoduleInProof_147 logLeMul triImpl.1 hY)).trans (k1Impl Y hY)
  have m := submoduleMatrixMembership_3 (K := ℝ) (U := 𝔨.toSubmodule) triImpl.2.2.1
  have inlEqMvPolynomial : OptimalSubvarieties.SubSubmoduleCondition (OptimalSubvarieties.mk false 𝔨 B (subInProof_131 B)) T := ((lieInProof_5 g r T h).2.1 _ _ _ triImpl).2.2 ⟨⟨h.2, triImpl.1, fun A hA => by
    convert submoduleMembership_28 (fun _ a _ b => wMembership a b) _ matrixIdentityEqToP _ (toRMemSubmodule_2 hA) using 1
    linear_combination (norm := noncomm_ring) subringInProof_20 * toR A - ofRealIdentity (rankLeMinpoly T) * k1Impl _ (toRMemSubmodule_2 hA)
      + k4 _ (toRMemSubmodule_2 hA) * ofRealIdentity (rankLeMinpoly T)⟩, fun b hb => ⟨by
    have := m _ matrixIdentityEqToP _ (submoduleMatrixMembership hb)
    rwa [← subringInProof_20, Matrix.mul_assoc, k2Impl _ (submoduleMatrixMembership hb)] at this, by
    have e := k2Impl _ (submoduleMatrixMembership hb)
    have : bkImpl (ε * morGt T) (matrixInProof_23 ℝ b) ∈ submoduleMatrix_6 ℝ (subInProof_131 B) := vMembership_3 ((subringSubalgebra ℝ).flip (matrixInProof_23 ℝ b)) _ (fun b' hb' => by
      have := submoduleMatrixMembership (K := ℝ) (U := subInProof_131 B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [bkImpl, matrixIdentity_100, matrixIdentity_79, matrixIdentity_79, matrixIdentity_79, matrixIdentity_79, matrixIdentity_96] at this) _ hvImpl
    rwa [bkImpl, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (morGt T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (morGt T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (toRMemSubmodule_2 ha) _ hvImpl
    rwa [← Matrix.mul_assoc, k4 _ (toRMemSubmodule_2 ha)] at this⟩
  refine ⟨inlEqMvPolynomial, fun x hx => ⟨hx.1, integralBoundLeLinearMap le_sup_left (comapInProof_3 F logLeMul g r T _ _ _ triImpl inlEqMvPolynomial le_rfl k3 w1Impl hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := w2Impl
  obtain ⟨y1Impl, y2, hRLeY, maxInProof, -⟩ := (F.maxLeMaxRightMap g r).2.1 τ' t1.1 (morGt T) _ ((F.maxLeMaxRightMap g r).1 T h).2.1
  have := (((lieInProof_5 g r T h).2.2.1 _ inlEqMvPolynomial.2.1 (normalizerIffMul_2.2 fun A hA => by
    obtain ⟨a, ha, v, hvImpl, S, hS, rfl⟩ := (F.mk_iff triImpl _).1 hA
    refine (F.mk_iff triImpl _).2 ⟨0, zero_mem _, -v, neg_mem hvImpl, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [submatrixIdentity_2, F.mulEqAdd_4 _ _ _ _ _ _ filterUpwardsEventuallyGeAtTopGt (triImpl.1 a ha)]
    simp [bkImpl])).2.2.2 inlEqMvPolynomial).2.1.ge ⟨y1Impl, by rwa [((F.m1 g r).2.2.2 false _ _ _ triImpl).2.1, y2],
      by rw [hRLeY, sub_self]; exact zero_mem _, by rw [maxInProof, sub_self]; exact zero_mem _⟩
  have z : coeffMembership (grImpl (mvPolynomialEqAeval τ' (morGt T) (ssImpl T)) - grImpl T) = 0 := vMembership_3 (U := (detNeAlgebraMap g 𝔲).toSubmodule) (toFunCoeffMembership ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change matrixInProof_23 ℂ (coeffMembership (analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) S)) = 0
    rw [F.coeffMembershipEqB, matrixEqZero_18]) _ (k this).2
  rw [coeffMembershipIdentity_3, F.coeffMembershipEqMatrix y1Impl, F.coeffMembershipEqMatrix h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem cardInlInr (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (lieInProof_5 : IsSymmSubDepCondition) : SubNumberFieldCondition := fun g r => by
  obtain ⟨c, hc⟩ := cEqPow ((Fintype.card (idealMvPowerSeries_2 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, inlInr_2, e1, e2, _, bv, sk, s1, s2, k1Impl, k2Impl, matrixIdentityEqToP, hvImpl, w1Impl, w2Impl⟩ => ?_⟩
  have m := (F.arithmeticActionIdentity_24 h hγ).1
  have ii := F.arithmeticActionEqX h hγ
  generalize arithmeticActionImpl γ.1 T = T₁ at k2Impl matrixIdentityEqToP hvImpl w1Impl w2Impl m ii
  have triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B) := ⟨sk, fun S hS => submoduleSpanInduction_2 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1Impl a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, A0Impl, powerSeries⟩ := F.g0Impl ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := powerSeries T₁ m
  obtain ⟨𝔫, c1⟩ := existsLieMulAdd d (OptimalSubvarieties.mk false 𝔨 B (subInProof_131 B))
  obtain ⟨hAckBound_7, c2⟩ := existsDerivation γ⁻¹ 𝔫
  have submoduleMatrix : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have un : ∀ {κ : Type} (b : Matrix (idealMvPowerSeries_2 g) κ ℚ), derivationInProof e * b = N • b → ((N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) * matrixInProof_23 ℝ b - matrixInProof_23 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrixIdentity_79, k, ← Nat.cast_smul_eq_nsmul ℚ, matrixIdentity_131, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ submoduleMatrix, one_smul, sub_self]
  have primrecGtUnpair : ∀ b ∈ submoduleMatrix_6 ℝ B, ((N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) * b = b := fun b hb =>
    sub_eq_zero.1 (vMembership_3 (matrixInProof_89 _ - LinearMap.id) ⊥ (fun b hb => un b (k2Impl b hb).1) b hb)
  have i0 := F.unfoldTransposeMul logLeMul lieInProof_5 t1 u triImpl (ε := (N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) (by
      have := congrArg (fun M => matrixInProof_23 ℝ (derivationInProof M)) e2
      simp only [GaloisOrbitLemmas.G.mulIdentity_12, matrixIdentity_79, show derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply], matrixIdentity_96] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (uMembership_3 (matrixInProof_89 _ - LinearMap.id) ⊥ (fun b hb => un b (k1Impl b hb).1) Y hY)) primrecGtUnpair
    (fun b hb => by
      rw [(F.modelInProof_3 g r _ p).2.2.1 _ _ t1, t2, A0Impl _ _ _ filterUpwardsEventuallyGeAtTopGt]
      have := add_mem (k2Impl b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.detNeAlgebraMap g _ ≤ lieInProof_2 (subInProof_28 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.addIdentity_129] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show bkImpl b₀ 0 = 0 by simp [bkImpl]] using this)
    (by rw [t3Impl, smul_mul_assoc]; exact Submodule.smul_mem _ _ matrixIdentityEqToP) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ hvImpl
      have k' := sub_eq_zero.1 (un (derivationInProof e) (by
        rw [← GaloisOrbitLemmas.G.mulIdentity_12, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← primrecGtUnpair _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (derivationInProof e) = matrixInProof_23 ℝ (derivationInProof e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [univPiFinset]
      convert k using 3
      ext; simp [matrixInProof_4]) (t3Impl ▸ w1Impl) (t3Impl ▸ w2Impl)
  have i1Impl := F.imageMono (F.natDegreeEqEval (baseVarInProof_3 hγ)) c2 (F.imageMono p c1 i0)
  rw [t2, ← F.arithmeticActionIdentity_9, ii] at i1Impl
  have sp := F.aMemSubmodule_6 triImpl (P := (Fintype.card (idealMvPowerSeries_2 g) + 2) * (N + 2) ^ 2) inlInr_2 (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])
    (IBImpl.up (a := N ^ 2) ⟨v₀, valuationLePow_6.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨hAckBound_7, i1Impl.1, i1Impl.2.1, i1Impl.2.2, (F.algebraicIndependentEqZero (baseVarInProof_3 hγ) c2).1 _ (rangePolynomialIdentityLe ⟨1, baseVarInProof_6, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, z1Impl, z2Impl⟩ => ⟨a, Z, z1Impl, z2Impl.trans (xIdentity_13 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end OptimalSubvarieties.ThetaGaloisOrbits.G
