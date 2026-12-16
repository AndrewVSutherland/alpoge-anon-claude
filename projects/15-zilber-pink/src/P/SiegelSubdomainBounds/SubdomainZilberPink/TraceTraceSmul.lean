import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition
import P.SiegelThetaBounds.ThetaCharacteristics.EvenFromBlocksMulVec

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.LieCoreConditionCondition
open Matrix SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma cardIdentityEqSingle (f : matrixSymplecticGroup g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : matrixSymplecticGroup g ℤ, derivationInProof z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [derivationInProof] using hz (i, j)
lemma mulMemAdd_4 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma derivationEqTrace_2 (A : matrixSymplecticGroup g ℤ) : (derivationInProof A).trace = (A.trace : ℤ) := by simp [derivationInProof, trace]
lemma totalDegreeEqAeval_2 (expLeNorm : SubmoduleFinrankCondition) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : matrixSymplecticGroup g ℤ, CoreCondition M ε 1 → CoreCondition M ε' 1 →
    (∀ A ∈ 𝔥, derivationInProof ε * A * derivationInProof ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, hAuxBnd⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((expLeNorm g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact hAuxBnd ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := cardIdentityEqSingle A
  obtain ⟨b, b0Impl, B', eB⟩ := cardIdentityEqSingle B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← derivationEqTrace_2, mulMemAdd_4, mulMemAdd_4, mulMemAdd_4, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := hPowIdentity_8.matrixIff.1 h1
  obtain ⟨C', hC'⟩ := hPowIdentity_8.matrixIff.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := derivationEqTrace_2 (B' * A')
  rw [t, mulMemAdd_4, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, b0Impl] using this
lemma eqOrNeRoot (γ : submoduleAddSubmonoid g) : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := by
  rw [← mulMemAdd_4, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma coreCondition_12 {M : ℕ} (γ : submoduleAddSubmonoid g) {δ : submoduleAddSubmonoid g} (h : CoreCondition M δ.1 1) : CoreCondition M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := hPowIdentity_8.matrixIff.1 h
  refine hPowIdentity_8.matrixIff.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma coreCondition_10 {M : ℕ} {δ : submoduleAddSubmonoid g} (h : CoreCondition M δ.1 1) : CoreCondition M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := hPowIdentity_8.matrixIff.1 h
  refine hPowIdentity_8.matrixIff.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem endInProof_2 (red : SubmoduleIsHomogeneousCondition) (fin : RelBoundSubmoduleSubmoduleCondition_2) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) : SubdomainZilberPink.LieCoreConditionCondition := by
  intro g 𝔥 τ₀ adm
  obtain ⟨inlEqMvPolynomial, -, -, dom, -⟩ := (dimInProof_5 g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (addBound_3 g 𝔥 τ₀ inlEqMvPolynomial).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => totalDegreeEqAeval_2 expLeNorm p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : submoduleAddSubmonoid g), ∀ σ ∈ existsSurjectiveMapRingHom 𝔥, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ derivationInProof α.1 * X * derivationInProof α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := mulVecLinArithmeticAction g _ (a2 α).1
    obtain ⟨𝔨, cjImpl⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ cjImpl
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((dimInProof_5 g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (eqOrNeRoot α)]; exact cjImpl
  obtain ⟨𝔨, k1Impl, k2Impl⟩ := k γ _ hτ' hγ
  obtain ⟨lieComap, k3, k4⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, mulMemAdd_4, ((a4Impl _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have coreCondition_55 : CoreCondition (M (lieComap, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨k3, k1Impl⟩))) (hδ i j)
  have idealSpan_2 : ∀ α β : submoduleAddSubmonoid g, derivationInProof (α * β).1 = derivationInProof α.1 * derivationInProof β.1 := fun α β => mulMemAdd_4 _ _
  have le := hM (lieComap, 𝔨) _ _ (coreCondition_12 γ (coreCondition_10 coreCondition_55)) (coreCondition_12 γ coreCondition_55) fun X hX => by
    have i := eqOrNeRoot (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (k2Impl _).1 ((k4 (derivationInProof (γ * δ)⁻¹.1 * X * derivationInProof (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, idealSpan_2, mul_assoc] using this
  refine ⟨derivationInProof δ.1 * A * derivationInProof δ⁻¹.1, (k2Impl _).2 (by
    simpa only [_root_.mul_inv_rev, idealSpan_2, mul_assoc] using le ((k4 A).1 hA)), ?_⟩
  have : matrixInProof_65 δ = (derivationInProof δ.1).map (Rat.castHom ℝ) := by ext i j; simp [matrixInProof_65, derivationInProof]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, eqOrNeRoot, mul_one]

end SubdomainZilberPink.LieCoreConditionCondition
