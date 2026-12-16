import P.SiegelModularVarieties.LieNormalizers.CenterInvariant
import P.SiegelModularVarieties.LieNormalizers.Term
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {g : ℕ}

theorem divEqInvMulAevalIdentityGt (τ : Pt g) (m : idealMvPowerSeries_2 g → ℤ) (N : ℕ) : (polynomialMvPolynomial τ fun i => (m i : ℚ) / N) = intermediateFieldInProof_2 τ ((N : ℂ)⁻¹ • zeroLocusGt m) := by
  rw [inrIdentity_2]; congr 1; ext i; simp [matrixMatrixEq, div_eq_inv_mul]
theorem iffPosOfDvdOfPosCastNeZero {σ : ℂ ≃+* ℂ} {τ τ' : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} :
    SrcTgtCoreConditionToRData σ τ τ' u ↔ τ ∈ pNeEval g ∧ τ' ∈ pNeEval g ∧ MatrixExpSymHNData (J (Fin g) ℤ) σ (intermediateFieldInProof_2 τ) (intermediateFieldInProof_2 τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.zModIdentity, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.zModIdentity, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, hvImpl⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := hvImpl N N' a b m
    rwa [divEqInvMulAevalIdentityGt, divEqInvMulAevalIdentityGt, ← matrixIdentity_73, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, hvImpl⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [divEqInvMulAevalIdentityGt, divEqInvMulAevalIdentityGt, ← matrixIdentity_73, ← mulVec_smul]
    exact hvImpl N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact addSubgroupMembership_2 m)
theorem toRCast (A : matrixSymplecticGroup g ℤ) : toR (derivationInProof A) = matrixInProof_6 A := by ext i j; simp [toR, derivationInProof, matrixIdentity_214]
theorem toRIdentity_3 (c : ℚ) (A : matrixSymplecticGroup g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by ext i j; simp [derivationInProof, mul_apply]
theorem mapApplyMatrixEq (c : ℤ) (A : matrixSymplecticGroup g ℤ) : derivationInProof (c • A) = (c : ℚ) • derivationInProof A := by
  ext i j; rw [derivationInProof, derivationInProof, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem oneApplyCastInjectiveEq_2 (A : matrixSymplecticGroup g ℤ) : derivationInProof Aᵀ = (derivationInProof A)ᵀ := rfl
theorem oneApplyCastInjectiveEq : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, derivationInProof, one_apply]
theorem injectiveInProof_6 {A B : matrixSymplecticGroup g ℤ} (h : derivationInProof A = derivationInProof B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem aevalIdentity_34 (α : matrixSymplecticGroup g ℚ) : ∃ (D : ℕ) (A : matrixSymplecticGroup g ℤ), 0 < D ∧ derivationInProof A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem isUnitToR {α : matrixSymplecticGroup g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem toRIdentity (l2Impl : TendstoFilterCondition) {α : matrixSymplecticGroup g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    castToBlocks α τ ∈ pNeEval g ∧ toR α * ofRealIdentity τ = ofRealIdentity (castToBlocks α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((l2Impl g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (isUnitToR h)]⟩
theorem arithmeticActionIdentity_16 (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g ∧ matrixInProof_6 γ.1 * ofRealIdentity τ = ofRealIdentity (arithmeticActionImpl γ.1 τ) * matrixInProof_6 γ.1 := by
  rw [(l2Impl g).1, ← toRCast]; exact toRIdentity l2Impl ((l2Impl g).2.1 γ).1 hτ
theorem arithmeticActionDistinct (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) (hχ : ∀ m, aevalIdentity_3 (γ.1 *ᵥ m) = aevalIdentity_3 m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, intermediateFieldInProof_2 τ y = κ * intermediateFieldInProof_2 (arithmeticActionImpl γ.1 τ) (matrixInProof_8 γ.1 *ᵥ y) :=
  matrixDistinct_9 (subgroupGtArithmeticAction l1 hτ) (subgroupGtArithmeticAction l1 (arithmeticActionIdentity_16 l2Impl γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (arithmeticActionIdentity_16 l2Impl γ hτ).2
theorem aevalIdentityIdentity_15 (l1 : coefficientNormImpl) {γ : matrixSymplecticGroup g ℤ} {N : ℕ} (h : CoreCondition (2 * N) γ 1 ∨ CoreCondition (2 * N) γ (-1)) (m : idealMvPowerSeries_2 g → ℤ) :
    aevalIdentity_3 (γ *ᵥ m) = aevalIdentity_3 m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : expSym 2 γ 1 := by
    rcases h with h | h
    · exact expSym.actionInProof h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (expSym.actionInProof h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : matrixSymplecticGroup g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : matrixSymplecticGroup g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (subgroupGtArithmeticAction l1 hτ).addIdentity_393]
theorem ringEquivGt (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) (hχ : ∀ m, aevalIdentity_3 (γ.1 *ᵥ m) = aevalIdentity_3 m) :
    SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) τ (arithmeticActionImpl γ.1 τ) fun _ => γ.1 :=
  iffPosOfDvdOfPosCastNeZero.2 ⟨hτ, (arithmeticActionIdentity_16 l2Impl γ hτ).1, ringEquivGt_2 (SymplecticGroup.mem_iff'.1 γ.2) (arithmeticActionDistinct l1 l2Impl γ hτ hχ)⟩

theorem srcTgt (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : CoreConditionRingEquivCondition := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => iffPosOfDvdOfPosCastNeZero.2 ⟨h.src, h'.tgt, (iffPosOfDvdOfPosCastNeZero.1 h).2.2.trans (iffPosOfDvdOfPosCastNeZero.1 h').2.2⟩,
    fun γ _ hτ h => ringEquivGt l1 l2Impl γ hτ (aevalIdentityIdentity_15 l1 (N := 2) h)⟩
theorem uAevalIdentity (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : USymplecticGroupCondition := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := aevalIdentity_34 α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, b1Impl, b2Impl, b3Impl⟩ := centerInvariant (subgroupGtArithmeticAction l1 h.src) (subgroupGtArithmeticAction l1 h'.src) (subgroupGtArithmeticAction l1 h.tgt) (subgroupGtArithmeticAction l1 h'.tgt)
    (iffPosOfDvdOfPosCastNeZero.1 h).2.2 (iffPosOfDvdOfPosCastNeZero.1 h').2.2 (A := A) hD (injectiveInProof_6 (by
      rw [mulIdentity_12, mulIdentity_12, oneApplyCastInjectiveEq_2, mapApplyMatrixEq, oneApplyCastInjectiveEq, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← toRCast, hA, toRIdentity_3, smul_mul_assoc, mul_smul_comm, (toRIdentity l2Impl hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • derivationInProof B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← oneApplyCastInjectiveEq, ← oneApplyCastInjectiveEq_2,
      ← mulIdentity_12, ← mulIdentity_12, b1Impl, mapApplyMatrixEq, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := toRIdentity l2Impl hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, b2Impl⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (isUnitToR hβ)).mul_right_cancel ?_
  rw [← c2, toRIdentity_3, toRCast, smul_mul_assoc, mul_smul_comm, b3Impl]
theorem fderivIdentityTgt (l1 : coefficientNormImpl) : CoreConditionToRCondition := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (iffPosOfDvdOfPosCastNeZero.1 h).2.2.fderivIdentity (subgroupGtArithmeticAction l1 h.tgt)
    exact ⟨w, iffPosOfDvdOfPosCastNeZero.2 ⟨h.tgt, h.src, a⟩, fun N hN => subalgebraIffIdeal.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := aevalIdentity_34 φ
    obtain ⟨Δ, T, a, b, c⟩ := expSymEqMatrix (subgroupGtArithmeticAction l1 h.src) (subgroupGtArithmeticAction l1 h.tgt) (iffPosOfDvdOfPosCastNeZero.1 h).2.2 (φ := A) (by
      rw [← toRCast, hA, toRIdentity_3, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • derivationInProof (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => subalgebraIffIdeal.2 ?_⟩, ?_⟩
    · rw [mapApplyMatrixEq, mapApplyMatrixEq, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, matrixZModEqZMod, matrixZModEqZMod N Δ (T * _), subalgebraIffIdeal.1 (b N hN)]
    · rw [toRIdentity_3, toRCast, matrixIdentity_619]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end SiegelModularVarieties.ThetaGaloisAction
