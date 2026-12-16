import P.MumfordTateHeights.EffectiveLieBounds.MkIff
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem MvPolynomialIsHomogeneousCondition_2.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : MvPolynomialIsHomogeneousCondition_2 D α) (h' : MvPolynomialIsHomogeneousCondition_2 D' β) :
    MvPolynomialIsHomogeneousCondition_2 (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem MvPolynomialIsHomogeneousCondition_2.int (A : Matrix m n ℤ) : MvPolynomialIsHomogeneousCondition_2 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem MvPolynomialIsHomogeneousCondition_2.up {D D' : ℕ} {α : Matrix m n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 D α) (h' : 0 < D') : MvPolynomialIsHomogeneousCondition_2 (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem MvPolynomialIsHomogeneousCondition_2.fderivIdentity {D : ℕ} {α : matrixSymplecticGroup g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : MvPolynomialIsHomogeneousCondition_2 D α) : MvPolynomialIsHomogeneousCondition_2 D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change derivationInProof _ = _
  rw [colIdentityMemValuationSubring.mulIdentity_12, colIdentityMemValuationSubring.mulIdentity_12, colIdentityMemValuationSubring.derivationIdentity_20, j, SymplecticGroup.inv_eq_symplectic_inv _ s, derivationInProof, transpose_map, e]
  simp
theorem MvPolynomialIsHomogeneousCondition_2.integralIdentityIdentity_2 {D : ℕ} {α β : matrixSymplecticGroup g ℚ} {u u' u'' : ℕ → matrixSymplecticGroup g ℤ} (h : MvPolynomialIsHomogeneousCondition_2 D α) (l : SrcSubMembershipConstSrcData u u'' α β)
    (i : ∀ N, 0 < N → CoreCondition N (u' N * u N) 1) : MvPolynomialIsHomogeneousCondition_2 D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [derivationInProof, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : CoreCondition D₀ (D • B) 0 := by
    have c1 := colIdentityMemValuationSubring.matrixIff.1 (c D₀ d)
    have i1Impl := colIdentityMemValuationSubring.matrixIff.1 (i D₀ d)
    have z : CoreCondition D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, colIdentityMemValuationSubring.matrixIff] at z
    rw [map_mul, map_one, mul_eq_one_comm] at i1Impl
    simp only [map_mul, map_nsmul, map_zero, colIdentityMemValuationSubring.matrixIff] at c1 z ⊢
    rw [← mul_one (D • _), ← i1Impl, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [derivationInProof, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem mulMemMulVecMulVec {α β : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (h' : mapMatrixIdentity_2 β) : mapMatrixIdentity_2 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem oneMemOneMulVec : mapMatrixIdentity_2 (1 : matrixSymplecticGroup (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem arithmeticActionIdentity_2 (E : Ext) {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : castToBlocks α⁻¹ (castToBlocks α T) = T := by
  rw [← ((E.matrixIdentity_5.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.matrixIdentity_5.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem offElim {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {L : Sub r} (t : ToSubmoduleLieCondition Y 𝔨 B L) (h : Y ≤ Y') :
    ToSubmoduleLieCondition Y' 𝔨 B L := ⟨t.1, wordInProof t.2.1 h, wordInProof t.2.2.1 h, wordInProof t.2.2.2 h⟩
theorem finsuppSupportedIUnionNe {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    co M T ≠ 0 := fun e => ((submoduleInProof_8.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem existsSepDerivation (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : Pt (g + r)}
    (a : F.ClosedConditionDimCondition_2 (detEqUniv g r) (co M) σ T U) (b : F.ClosedConditionDimCondition_2 (detEqUniv g r) (co M) σ T V) :
    ∃ γ, mapMatrixIdentity_2 γ ∧ MvPolynomialIsHomogeneousCondition_2 1 γ ∧ V = castToBlocks γ U := by
  obtain ⟨γ, h, e⟩ := submoduleInProof_8.sep U a.2.1 V b.2.1 (simpAllOneNeZero ((mulDivMulLeftEq b.2.2).trans (mulDivMulLeftEq a.2.2).symm))
  exact ⟨derivationInProof γ.1, ((E.matrixIdentity_5.2.1 g r).2.2.1 γ ((submoduleInProof_8.mem γ).1 h).1).1, MvPolynomialIsHomogeneousCondition_2.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem goodSupportedBound : ExtTUConditionCondition_2 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, submoduleInProof_8, gc⟩ := E.b
  refine supportedBound (dvdMulRightDvdMulLeftGt (hH g) (onePosAbsurdLt _ (g + 1) fun a _ => dvdMulRightDvdMulLeftGt (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! countablePolynomial hP using fun a ha => (lv a ha).1 (g - a) r
  choose algebraMapInProof hL using fun a => hL a r
  choose countableAlgebraicNumbers hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := rangeLePow (fun a => countablePolynomial a + algebraMapInProof a + countableAlgebraicNumbers a + cH + Fintype.card (elimAddCases a r M) ^ 2) g
  have pYImpl := (PrImpl.idImpl.add PrImpl.starIdentity).pow cN
  have pV := (pYImpl.add PrImpl.starIdentity).pow c1
  obtain ⟨c, hc⟩ := (((PrImpl.const c1).mul (pV.mul (pV.add PrImpl.ackMembership))).add (pV.mul pV)).add
    ((((pYImpl.mul pV).add ((pV.add pYImpl).add (((PrImpl.ackMembership.add PrImpl.idImpl).add PrImpl.starIdentity).pow c1))).add PrImpl.starIdentity).pow c1)
  refine ⟨c, fun X T k _ y logLeSubmodule hT comapInProof => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, IdealBindTheory, eα, t, ad, hvImpl, ins⟩ := hN X T hT.1 comapInProof
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, valuationLtOne⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, hTgt_8⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, hTgt_15⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change castToBlocks α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, modularFormEta, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad hvImpl
  have := p₂.2.1
  have := existsNumberFieldFinrank k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl IdealBindTheory (by omega)
  have primrecGtUnpair := up X Y (countablePolynomial g₁) le_rfl le_rfl (by omega)
  have hX := (hc X logLeSubmodule).2
  beta_reduce at hX
  have valueEqZero_27 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 primrecGtUnpair valueEqZero_27 hX1
  refine ⟨g₀, by omega, T₀ + distBound_6 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' imageInProof_22 𝔲 Z hu z cjImpl tgtInProof_2 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ countablePolynomial g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have y0Impl := valueNonneg_2 y
    have a := ((h0.1 _ _).2.2.2 k y (finsuppSupportedIUnionNe (submoduleInProof_8 _ r M _ _ valuationLtOne) hT.1) hT.2.2).1
    have a₁ : sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : sInfAlg (co M (T₀ + distBound_6 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (elimAddCases g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (finsuppSupportedIUnionNe (submoduleInProof_8 _ r M _ _ hTgt_8) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (elimAddCases g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have SubalgebraAddBoundMatrixIdentityData := xNonneg nb
  obtain ⟨n₁, s1, s2, s3Impl, -⟩ := shift E m₁ modularFormEta.neg
  have hTgt_2 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S modularFormEta
  have hDistBoundEqMatrixIdentity : OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) (T₁ + distBound_6 g₁ (-S)) := ((E.matrixIdentity_5.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ hvImpl, by rwa [s3Impl, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, cUImpl⟩ := gc _ r M M0 valuationLtOne.overSpec σ (mvPolynomialIdentity_72 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, hOverSpec⟩ := gc _ r M M0 hTgt_8.overSpec σ (mvPolynomialIdentity_72 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 hTgt_15.overSpec σ (mvPolynomialIdentity_72 M0 z) _ n₁
  obtain ⟨γ, hCone, derivationMk_3, rfl⟩ := existsSepDerivation E (submoduleInProof_8 _ r M _ _ valuationLtOne) cUImpl cjImpl
  obtain ⟨γ₀, hSubmodule_14, hSubmodule_15, e₀⟩ := existsSepDerivation E (submoduleInProof_8 _ r M _ _ hTgt_8) tgtInProof_2 hOverSpec
  have hOneIdentityIdentity := hQ g₀ γ₀ 1 1 _ Z _ _ hSubmodule_14 oneMemOneMulVec hSubmodule_15 (colIdentityMemValuationSubring.oneIdentity_5 ▸ MvPolynomialIsHomogeneousCondition_2.int 1) (submoduleMemSup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at hOneIdentityIdentity
  obtain ⟨lamSubmodule, mk₂, -⟩ := ((E.overSpec.2.1 _ _).1 σ _ _ _ (((E.overSpec.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (ringHomEqSupport r)
  change SrcTgtPureClsData σ (morSubalgebraEndGt _ _) (morSubalgebraEndGt _ _) _ at mk₂
  rw [hTgt_2, ← eα] at mk₂
  obtain ⟨β, pβ, prodEqZero, eβ⟩ := g2 _ r σ T U _ u lamSubmodule α pα mk mk₂
  obtain ⟨u', -, valuationEqOne_8⟩ := ((E.overSpec.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, lieComap, B', hTgt_7, hTgt_9, hTgt_13, t', addLtR⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t hDistBoundEqMatrixIdentity
  obtain ⟨β₂, hTgt_14, hTgt_10, hTgt_11⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ hTgt_7 hTgt_9
  have hAlgebraMapIdentity_153 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ algebraMapInProof g₁ + Y) _ 𝔨 B lieComap B' L 𝔲 (offElim t (Nat.le_add_left _ _))
    (offElim t' (Nat.le_add_right _ _)) hDistBoundEqMatrixIdentity addLtR hu (hTgt_2.symm ▸ ins) hOneIdentityIdentity
  rw [hTgt_2, ← eα, ← hTgt_11, eβ, ← ((E.matrixIdentity_5.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ hTgt_14] at hAlgebraMapIdentity_153
  have hMinIdentity := mulMemMulVecMulVec hTgt_14 pβ
  have nonunitsCondition_3 := (E.matrixIdentity_5.2.2.2.2.2.1 _ r _ hMinIdentity).1
  have hLeRflIdentity_21 := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (mulMemMulVecMulVec hCone nonunitsCondition_3) (E.matrixIdentity_5.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using derivationMk_3.mul ((hTgt_10.mul (dα.integralIdentityIdentity_2 prodEqZero valuationEqOne_8)).fderivIdentity hMinIdentity.1)) ((dα.fderivIdentity pα.1).up hTgt_9.1) hu hAlgebraMapIdentity_153
  rw [arithmeticActionIdentity_2 E pα hT.1, ((E.matrixIdentity_5.2.2.2.1 _ r _ ((E.matrixIdentity_5.2.2.2.1 _ r U mk.tgt).2.2.2 _ hMinIdentity).1).2.2.2 _ nonunitsCondition_3).2.2 _ hCone,
    arithmeticActionIdentity_2 E hMinIdentity mk.tgt] at hLeRflIdentity_21
  refine candLe hLeRflIdentity_21 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (algebraMapInProof g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 IdealBindTheory).trans v2
    have gLePow : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast hTgt_13) v1
    have isDedekindDomainHeightOneSpectrum : (1 + Z + 2) ^ countableAlgebraicNumbers g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end OptimalSubvarieties.EffectiveLieBounds
