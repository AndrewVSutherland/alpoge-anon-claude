import P.MumfordTateHeights.EffectiveLieBounds.MulMembershipEqAdd
import P.SiegelModularVarieties.ThetaCharacteristicMaps.MkIffMatchScalars
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 matrixIdentity_79 matrixIdentity_131 matrixIdentity_100 matrixIdentity_96 lieInProof_8 wMembership subInProof_131 IBImpl SubmoduleSubmoduleLieCondition_4 frameInProof matrixInProof_89 matrixInProof_60 matrixOneApply)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure MvPolynomialTotalDegreeCondition (N : ℕ) (ε : matrixSymplecticGroup g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (T : Pt (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B)
  s1 : SubmoduleSpanCondition 𝔨.toSubmodule N
  s2 : SubmoduleSpanCondition B N
  k1Impl : ∀ a ∈ 𝔨, ε * a = a
  k2Impl : ∀ b ∈ B, ε * b = b
  matrixIdentityEqToP : matrixInProof_23 ℝ ε * ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔨
  hvImpl : matrixInProof_23 ℝ ε * morGt T ∈ submoduleMatrix_6 ℝ B
  unfoldTransposeMul : SubmoduleSubmoduleLieCondition_4 ⊥ (mk false 𝔨 B (subInProof_131 B)) T

theorem matrixEqY_6 {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ submoduleMatrix_6 ℝ U, matrixInProof_23 ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := matrixInProof_89 (matrixInProof_23 ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (matrixIdentity_79 ε b).symm.trans (congrArg (matrixInProof_23 ℝ) (h b hb))) y
theorem subringIdentity_10 (E : Ext) (F : frameInProof) {N : ℕ} {T : Pt (g + r)} (m : T ∈ detEqUniv g r) (h : ThetaGaloisOrbits.CutOutInWeightImpl N T) :
    ∃ β ε 𝔨 B, mapMatrixIdentity_2 β ∧ MvPolynomialIsHomogeneousCondition_2 (2 * N * N) β ∧ subringInProof_5 (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ MvPolynomialTotalDegreeCondition N ε 𝔨 B (castToBlocks β T) := by
  obtain ⟨e, 𝔨, B, v₀, inlInr_2, e1, e2, be, -, sk, s1, s2, k1Impl, k2Impl, matrixIdentityEqToP, hvImpl, w1Impl, w2Impl⟩ := h
  have triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B) := ⟨sk, fun S hS => ThetaGaloisOrbits.G.submoduleSpanInduction_2 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1Impl a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, A0Impl, powerSeries⟩ := F.g0Impl ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := powerSeries T m
  have submoduleMatrix : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have un : ∀ {κ : Type} (b : Matrix (idealMvPowerSeries_2 g) κ ℚ), derivationInProof e * b = N • b → ((N : ℚ)⁻¹ • derivationInProof e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ submoduleMatrix]
  have eeImpl : ((N : ℚ)⁻¹ • derivationInProof e) * ((N : ℚ)⁻¹ • derivationInProof e) = (N : ℚ)⁻¹ • derivationInProof e := by
    rw [Matrix.mul_smul, un (derivationInProof e) (by rw [← colIdentityMemValuationSubring.mulIdentity_12, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • derivationInProof e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • derivationInProof e) := by
    have := congrArg derivationInProof e2
    rw [colIdentityMemValuationSubring.mulIdentity_12, colIdentityMemValuationSubring.mulIdentity_12, show derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have smImpl : subringInProof_5 (N ^ 2) ((N : ℚ)⁻¹ • derivationInProof e) := ⟨N, e, inlInr_2, Nat.le_self_pow two_ne_zero N,
    ThetaGaloisOrbits.G.valuationLePow_6.1 (by exact_mod_cast be), (smul_inv_smul₀ submoduleMatrix _).symm⟩
  have j1Impl : matrixInProof_23 ℝ ((N : ℚ)⁻¹ • derivationInProof e) * ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔨 := by
    rw [matrixIdentity_131, smul_mul_assoc]; exact Submodule.smul_mem _ _ matrixIdentityEqToP
  have v1 : matrixInProof_23 ℝ ((N : ℚ)⁻¹ • derivationInProof e) * morGt T - matrixInProof_4 ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ submoduleMatrix_6 ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) hvImpl using 1
    rw [matrixIdentity_131, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [matrixInProof_4]
  have b1Impl := fun a ha => un a (k1Impl a ha).1
  have b2Impl := fun a ha => un a (k2Impl a ha).1
  generalize (N : ℚ)⁻¹ • derivationInProof e = ε at eeImpl ad smImpl j1Impl v1 b1Impl b2Impl
  have u1 : ∀ Y ∈ submoduleInProof_2 𝔨, matrixInProof_23 ℝ ε * Y = Y := matrixEqY_6 (U := 𝔨.toSubmodule) b1Impl
  have primrecGtUnpair : ∀ b ∈ submoduleMatrix_6 ℝ B, matrixInProof_23 ℝ ε * b = b := matrixEqY_6 b2Impl
  have v2 : matrixInProof_23 ℝ ε * morGt (castToBlocks (mulMembership 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ submoduleMatrix_6 ℝ B := by
    rwa [← primrecGtUnpair _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← matrixIdentity_79, eeImpl, ← Matrix.mul_sub, ← univPiFinset] at v1
  refine ⟨_, ε, 𝔨, B, (F.modelInProof_3 g r _ p).1, (mulMembership_17 (matrixInProof_657 inlInr_2) (by simpa using (MvPolynomialIsHomogeneousCondition_2.int v₀).evalLePow inlInr_2) (matrixInProof_496 inlInr_2)).fderivIdentity p.1,
    smImpl, eeImpl, fun z => ?_, ad, triImpl, s1, s2, b1Impl, b2Impl, t3Impl.symm ▸ j1Impl, v2, F.unfoldTransposeMul E.fr.frameInProof_5 E.matrixIdentity_5.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) triImpl (ε := matrixInProof_23 ℝ ε) (by
        have := congrArg (matrixInProof_23 ℝ) ad
        rwa [matrixIdentity_79, matrixIdentity_79, matrixIdentity_96] at this) u1 primrecGtUnpair (fun b hb => ?_) (t3Impl.symm ▸ j1Impl) v2 (t3Impl ▸ w1Impl) (t3Impl ▸ w2Impl)⟩
  · obtain ⟨τ', x, y⟩ := w2Impl
    have := u1 _ x.2
    rw [z, ThetaGaloisOrbits.G.matrixEqZero_18, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.modelInProof_3 g r _ p).2.2.1 _ _ t1, t2, A0Impl _ _ _ ThetaGaloisOrbits.G.filterUpwardsEventuallyGeAtTopGt]
    have := add_mem (k2Impl b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.detNeAlgebraMap g _ ≤ lieInProof_2 (subInProof_28 r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.addIdentity_129] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show bkImpl b₀ 0 = 0 by simp [bkImpl]] using this

theorem mulVecLinInProof_5 {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : SubmoduleSpanCondition U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, IBImpl N a → IBImpl K (t • φ a)) : SubmoduleSpanCondition V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine submoduleIdentity_11 φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem mulIdentity_1426 {R : Type} [CommRing R] {ε Y : matrixSymplecticGroup g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : SubringIsHomogeneousOneData Y)
    (b : SubringIsHomogeneousOneData (ε * Y)) : Y * ε = ε * Y := by
  unfold SubringIsHomogeneousOneData at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem mulMembershipEqMorGt_2 (E : Ext) (F : frameInProof) (hD : subringMvPowerSeries) {N P D : ℕ} {ε α : matrixSymplecticGroup (g₀ + g₁) ℚ} {𝔨 B} {T : Pt ((g₀ + g₁) + r)}
    (C : MvPolynomialTotalDegreeCondition N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (D0Impl : 0 < D)
    (hα : IBImpl (P ^ 1) ((D : ℚ) • α)) (BinaryPolynomialImpl : 2 ≤ P) (hn : Fintype.card (idealMvPowerSeries_2 (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ detEqUniv g₀ r, ∃ T₁ ∈ detEqUniv g₁ r, ∃ modelLie B₁, castToBlocks (mulMembership α 0 0) T = morSubalgebraEndGt T₀ T₁ ∧ ToSubmoduleLieCondition (P ^ 9) modelLie B₁ (subInProof_131 B) ∧
      SiegelModularVarieties.IntegralIdentityLogCondition modelLie (rankLeMinpoly T₁) ∧ morGt T₁ ∈ submoduleMatrix_6 ℝ B₁ ∧ RingExpCharProveClosedDistance modelLie B₁ (subInProof_131 B) (morSubalgebraEndGt T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.unfoldTransposeMul.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D0Impl.ne'
  have ii : IBImpl (P ^ 0) (evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀)) := ⟨evalEqZero_2 ℤ _, fun x y => by
    simp only [evalEqZero_2, submatrix_apply, one_apply]; split_ifs <;> simp, oneApplyApplyIteEq (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (idealMvPowerSeries_2 g₁) (idealMvPowerSeries_2 (g₀ + g₁)) ℚ, (evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (idealMvPowerSeries_2 (g₀ + g₁)) (idealMvPowerSeries_2 g₁) ℚ, α⁻¹ * evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have i1Impl : IBImpl (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.algebraicIndependentEqZero.mul hn hα
  have i2Impl : IBImpl (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((matrixOneApply.existsCharZeroIsAlgClosed.mul hn hα.algebraicIndependentEqZero).mul hn matrixOneApply).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have p3Impl : evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, p3Impl, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← p3Impl, ← Matrix.mul_assoc, mulEqOne_31 hh, Matrix.one_mul]
  have primrecGtPair : ψ' * (evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have primrecGt : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← mulIdentity_137, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have mulVecAddMulVecSmul : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose primrecGt
  have k4 : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (mulIdentity_1426 C.adj (C.triImpl.1 a h) ((C.k1Impl a h).symm ▸ C.triImpl.1 a h)).trans (C.k1Impl a h)
  have mm : ∀ {κ : Type} (a : matrixSymplecticGroup (g₀ + g₁) ℚ) (x : Matrix (idealMvPowerSeries_2 (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨modelLie, hLie_7⟩ : ∃ modelLie : Lie g₁, ∀ x, x ∈ modelLie ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨lieInProof_8 _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, wMembership x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.k1Impl b y), mm b a (C.k1Impl a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have bbImpl : ∀ b ∈ B, ∀ b' : OptimalSubvarieties.subringInProof_9 (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, primrecGt, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.k2Impl b h]
  have triImpl : ConstVarSaturationData modelLie (B.map (matrixInProof_89 ψ)) (subInProof_131 B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (hLie_7 x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.triImpl.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [SubringIsHomogeneousOneData, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, primrecGt, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), mulVecAddMulVecSmul]
      simpa only [Matrix.mul_assoc] using this, C.triImpl.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (hLie_7 x).1 h
      exact ⟨_, C.triImpl.2.2.1 a w b y, z ▸ (mm a b (C.k2Impl b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (bbImpl b x b') (bbImpl b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := mulMembershipEqMorGt E s (0 : OptimalSubvarieties.subringInProof_9 _ r ℚ) isSymm_zero m
  have lieLeNorm : matrixInProof_23 ℝ α⁻¹ * matrixInProof_23 ℝ α = 1 := by rw [← matrixIdentity_79, nonsing_inv_mul _ d, ThetaGaloisOrbits.G.matrixEqOne_14]
  have hMulMembershipEqMatrix_2 : ofRealIdentity (rankLeMinpoly (castToBlocks (mulMembership α 0 0) T)) = matrixInProof_23 ℝ α * ofRealIdentity (rankLeMinpoly T) * matrixInProof_23 ℝ α⁻¹ := by
    rw [a2, (((F.l2Impl _).2.2.2 α s).2 (rankLeMinpoly T) m.2).2.1, ← inv_eq_left_inv lieLeNorm]; rfl
  have ir : matrixInProof_23 ℝ (evalEqZero_2 ℚ (@Fin.natAdd g₁ g₀)) = evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀) := oneApplyApplyIteEq (Rat.castHom ℝ) _
  have q1Impl : (evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀))ᵀ * matrixInProof_23 ℝ α = matrixInProof_23 ℝ ψ * matrixInProof_23 ℝ ε := by rw [← matrixIdentity_79, p2, ← hψ, matrixIdentity_79, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : matrixSymplecticGroup g₁ ℝ) = matrixInProof_23 ℝ α * matrixInProof_23 ℝ ε * matrixInProof_23 ℝ α⁻¹ := by
      rw [← matrixIdentity_79, ← matrixIdentity_79, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((mapMatrixIdentity_4 (Rat.castHom ℝ) 1).trans (congrArg _ ThetaGaloisOrbits.G.matrixEqOne_14)).symm
    have y := mulIdentity_1426 (ε := matrixInProof_23 ℝ ε) (by
      have := congrArg (matrixInProof_23 ℝ) C.adj
      rwa [matrixIdentity_79, matrixIdentity_79, matrixIdentity_96] at this) ((F.l1 _).1 (rankLeMinpoly T) m.2).2.1 (GaloisOrbitLemmas.G.submoduleInProof_147 E.fr.frameInProof_5 C.triImpl.1 C.matrixIdentityEqToP)
    rw [hMulMembershipEqMatrix_2, x]
    linear_combination (norm := noncomm_ring) matrixInProof_23 ℝ α * ofRealIdentity (rankLeMinpoly T) * lieLeNorm * matrixInProof_23 ℝ ε * matrixInProof_23 ℝ α⁻¹ + matrixInProof_23 ℝ α * y * matrixInProof_23 ℝ α⁻¹
      - matrixInProof_23 ℝ α * matrixInProof_23 ℝ ε * lieLeNorm * ofRealIdentity (rankLeMinpoly T) * matrixInProof_23 ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : morGt (morSubalgebraEndGt T₀ T₁) = evalEqZero_2 ℝ (@Fin.castAdd g₀ g₁) * morGt T₀ + evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀) * morGt T₁ := c2
  have disjointCen := mulEqZero_5 (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (castAddNeNatAdd y x).symm
  refine ⟨T₀, m₀, T₁, m₁, modelLie, _, eT, ⟨triImpl, mulVecLinInProof_5 (matrixInProof_60 ψ' ∘ₗ matrixInProof_89 ψ) C.s1 hLie_7 (mul_ne_zero D1 D1) fun a h => ?_,
    mulVecLinInProof_5 (matrixInProof_89 ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => submoduleIdentity_11 .id ?_ h⟩, ⟨m₁.2, triImpl.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (i1Impl.mul hn (h.up hN)).mul hn i2Impl
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (i1Impl.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (subringSubalgebra ℚ).flip b' b ∈ _
    refine submoduleIdentity_11 _ (fun b z => ?_) (C.s2 x)
    change subringSubalgebra ℚ b b' ∈ _
    refine submoduleIdentity_11 _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((IBImpl.up z.2 hN).bkImpl BinaryPolynomialImpl hn (IBImpl.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ hMulMembershipEqMatrix_2))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, mulEqA_2 hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, disjointCen, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q1Impl, Matrix.mul_assoc, ← ir,
      ← matrixIdentity_79 α⁻¹, hψ', Matrix.mul_assoc (matrixInProof_23 ℝ ψ) (matrixInProof_23 ℝ ε)] at this
    rw [this]
    exact vMembership_3 (U := 𝔨.toSubmodule) (matrixInProof_60 (matrixInProof_23 ℝ ψ') ∘ₗ matrixInProof_89 (matrixInProof_23 ℝ ψ)) (submoduleMatrix_6 ℝ modelLie.toSubmodule) (fun a h => by
      have := submoduleMatrixMembership (K := ℝ) (U := modelLie.toSubmodule) ((hLie_7 _).2 ⟨a, h, rfl⟩)
      rwa [matrixIdentity_79, matrixIdentity_79] at this) _ C.matrixIdentityEqToP
  · have := congrArg ((evalEqZero_2 ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, disjointCen, mulEqOne_31 hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show matrixInProof_4 (0 : OptimalSubvarieties.subringInProof_9 _ r ℚ) = 0 from ThetaGaloisOrbits.G.matrixEqZero_18, add_zero, ← Matrix.mul_assoc, show toR α = matrixInProof_23 ℝ α from rfl, q1Impl,
      Matrix.mul_assoc] at this
    rw [this]
    exact vMembership_3 (matrixInProof_89 (matrixInProof_23 ℝ ψ)) _ (fun a h => by
      have := submoduleMatrixMembership (K := ℝ) (U := B.map (matrixInProof_89 ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [matrixIdentity_79] at this) _ C.hvImpl
  · have p := mulMembership_2 E s (0 : OptimalSubvarieties.subringInProof_9 _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := ThetaGaloisOrbits.G.existsLieMulAdd (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (subInProof_131 B))
    have i := (F.imageMono p c C.unfoldTransposeMul).2.1
    rw [eT] at i
    refine integralBoundBound_2 (sup_le le_rfl fun A h => ?_) (i ⟨x.1, integralBoundBound_2 (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (isUnitIff E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, subringEqZero E.matrixIdentity_5.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (lieIff_3 (injectiveInProof_35 hh)).1 h
      obtain ⟨_, y1Impl, _, ⟨v, y2, rfl⟩, S, hRLeY, rfl⟩ := (iffMkIffToC E triImpl).1 y
      obtain ⟨a, maxInProof, rfl⟩ := (hLie_7 _).1 y1Impl
      have := (c _).1 ((iffMkIffToC E C.triImpl).2 ⟨a, maxInProof, v, y2, S, hRLeY, rfl⟩)
      rw [mulMembershipEqAdd E s 0 isSymm_zero 0 (C.triImpl.1 a maxInProof)] at this
      change up _ (analyticAtIdentity 0 _ (ψ * v) S) ∈ _
      rw [mulIdentity_155, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p3Impl, Matrix.mul_assoc _ ψ', primrecGtPair,
        Matrix.mul_assoc α ε a, C.k1Impl a maxInProof, Matrix.mul_assoc α ε v, C.k2Impl v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        k4 a maxInProof]
      simpa [bkImpl] using this

theorem frameMatrixIdentity (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition) : ExtSubmoduleConditionCondition_2 := by
  intro E hS _ hD _ g r
  have F : frameInProof := ⟨E.fr.hL1Impl, E.fr.hL2, E.matrixIdentity_5.1, E.matrixIdentity_5.2.1, E.matrixIdentity_5.2.2.1, E.matrixIdentity_5.2.2.2.1, E.matrixIdentity_5.2.2.2.2.1, E.matrixIdentity_5.2.2.2.2.2.1, modelInProof_5, hCardBound_3⟩
  obtain ⟨cS, hS⟩ := hS g
  have pPImpl := (((PrImpl.const (Fintype.card (idealMvPowerSeries_2 g))).add PrImpl.starIdentity).add (((PrImpl.idImpl.pow 2).add PrImpl.starIdentity).pow cS)).add PrImpl.idImpl
  obtain ⟨c, hc⟩ := (pPImpl.pow 9).add (((PrImpl.starIdentity.mul pPImpl).mul pPImpl).mul ((PrImpl.starIdentity.mul PrImpl.idImpl).mul PrImpl.idImpl))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, addBound_2⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, hSymplecticGroupIdentity, smImpl, eeImpl, e0, C⟩ := subringIdentity_10 E F (F.arithmeticActionIdentity_24 m hγ).1 addBound_2
  obtain ⟨k, neBotIffMemIff, α, s, ⟨D, A, D0Impl, IdealBindTheory, bAImpl, eA⟩, e⟩ := hS _ ε smImpl eeImpl C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le neBotIffMemIff
  have dg : (diagonal fun i : idealMvPowerSeries_2 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← castAddEqOne k g₁, mul_add, tagEq (diagonalIdentity_5 _ _), tagEq (diagonalIdentity_5 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans onePointIdentity_2) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (idealMvPowerSeries_2 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, modelLie, B₁, eT, t, r1⟩ := mulMembershipEqMorGt_2 E F hD (P := P) C s e D0Impl
    (IBImpl.up (show IBImpl ((N ^ 2 + 2) ^ cS) _ from ⟨A, bAImpl, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := mulMembership_2 E s (0 : OptimalSubvarieties.subringInProof_9 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, mulMembership α 0 0 * β * derivationInProof γ.1,
    _, T₀, m₀, T₁, m₁, modelLie, B₁, _, mulMemMulVecMulVec (mulMemMulVecMulVec p pβ) (F.natDegreeEqEval hγ),
    ((mulMembership_17 ⟨D0Impl, A, eA⟩ (matrixInProof_496 D0Impl) (matrixInProof_496 D0Impl)).mul hSymplecticGroupIdentity).mul (MvPolynomialIsHomogeneousCondition_2.int γ.1), ?_, ?_, offElim t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : matrixSymplecticGroup 0 ℚ) 0, onePointIdentity_2, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have inlInr_2 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have submoduleInProof_24 := inlInr_2.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change castToBlocks _ T = _
    rw [((F.modelInProof _ r T m).2.2.2 _ (F.natDegreeEqEval hγ)).2.2 _ (mulMemMulVecMulVec p pβ), ← F.arithmeticActionIdentity_9,
      ((F.modelInProof _ r _ (F.arithmeticActionIdentity_24 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end OptimalSubvarieties.EffectiveLieBounds
