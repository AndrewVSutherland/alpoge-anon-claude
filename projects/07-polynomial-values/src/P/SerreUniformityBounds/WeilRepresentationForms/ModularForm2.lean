module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace PrimeZModCondition_45

variable {N : ℕ}

def eisSummandInProof_4 (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def zMod_210 (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma zModMembership_12 {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (hvImpl : v ∈ eisSummandInProof_4 N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ eisSummandInProof_4 N (zMod_210 a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := hvImpl
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma zModIdentity_294 (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    zMod_210 (zMod_210 a M) M' = zMod_210 a (M * M') := by
  simp only [zMod_210, vecMul_vecMul, Matrix.map_mul]

lemma zModEqA_6 (a : Fin 2 → ZMod N) : zMod_210 a 1 = a := by
  simp [zMod_210]

lemma zModEqA_8 (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    zMod_210 a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨h00Impl, h01Impl, h10Impl, h11Impl⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00Impl, h01Impl, h10Impl, h11Impl]
  rw [zMod_210, h, vecMul_one]

lemma matrixEqOne_126 (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma matrixEqOne_43 (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def zMod_203 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    eisSummandInProof_4 N a ≃ eisSummandInProof_4 N (zMod_210 a γ) where
  toFun v := ⟨v.1 ᵥ* γ, zModMembership_12 v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := zModMembership_12 v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [zModIdentity_294, matrixEqOne_126, zModEqA_6] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrixEqOne_126, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrixEqOne_43, vecMul_one]

lemma zMod_226 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : eisSummandInProof_4 N a) :
    (zMod_203 a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def eisSummandInProof_2 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : eisSummandInProof_4 N a, eisSummand k x z

lemma eisSummandIdentity_3 (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    eisSummandInProof_2 a k ∣[k] γ = eisSummandInProof_2 (zMod_210 a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    eisSummandInProof_2, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (zMod_203 a γ).tsum_eq (eisSummand k · z)]
  simp only [zMod_226]

noncomputable def slashInvariantFormGamma_2 (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := eisSummandInProof_2 a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, eisSummandIdentity_3, zModEqA_8 a hA]

lemma eisSummandIdentity_2 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    slashInvariantFormGamma_2 a k z = eisSummandInProof_2 a k z := rfl

lemma tendstoLocallyUniformlyMemEis {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (eisSummandInProof_4 N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (eisSummandInProof_2 a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have primrecRelIdentity : Summable fun x : eisSummandInProof_4 N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ eisSummandInProof_4 N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, eisSummandInProof_2]
  intro K hK
  obtain ⟨A, B, hB, hSubsetVerticalStripOfIsCompact⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := primrecRelIdentity.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono hSubsetVerticalStripOfIsCompact
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma tendstoLocallyUniformlyOnStrict {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (eisSummandInProof_4 N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(slashInvariantFormGamma_2 a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact tendstoLocallyUniformlyMemEis hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem mDiff_18 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (slashInvariantFormGamma_2 a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕslashInvariantFormGamma_2 a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (slashInvariantFormGamma_2 a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (tendstoLocallyUniformlyOnStrict hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma eisSummandInProof_5 (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖eisSummandInProof_2 a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem isBoundedAtImInftyDivisibility_2 [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (slashInvariantFormGamma_2 a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, slashInvariantFormGamma_2] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, eisSummandIdentity_3, ← eisSummandIdentity_2,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (slashInvariantFormGamma_2 (zMod_210 a A) k) z]
  apply le_trans (eisSummandInProof_5 (zMod_210 a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def modularFormInProof_15 [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := slashInvariantFormGamma_2 a k
  slash_action_eq' := (slashInvariantFormGamma_2 a k).slash_action_eq'
  holo' := mDiff_18 hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ isBoundedAtImInftyDivisibility_2 a hk γ

end PrimeZModCondition_45

open PrimeZModCondition_45 in
theorem hkPowNeZero : PrimeZModCondition_45 := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • modularFormInProof_15 hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : eisSummandInProof_4 p a, eisSummand k x τ = _
  rw [tsum_subtype (eisSummandInProof_4 p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases hvImpl : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ eisSummandInProof_4 p a from hvImpl), hvImpl]
  · simp [Set.indicator_of_notMem (show v ∉ eisSummandInProof_4 p a from hvImpl), hvImpl]

end Arithmetic.Variants.ModularFormHeights
