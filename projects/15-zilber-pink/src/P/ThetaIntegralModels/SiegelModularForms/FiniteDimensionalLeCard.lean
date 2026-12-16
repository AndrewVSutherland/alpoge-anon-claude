module
public import P.ThetaIntegralModels.SiegelModularForms.FEqZero2
public import P.ThetaIntegralModels.SiegelModularForms.EquivPerm
public import P.ThetaIntegralModels.SiegelModularForms.PreimageEqF
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem submoduleSpanInduction_16 {M d : ℕ} (hM : 0 < M) {G : subalgebraOpens g} (hG : G ∈ submoduleSubalgebraOpens g M d) :
    LeRflOpensCondition ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (subfieldInProof_55 hM (sInfLeSubsetAdjoinLe g M hF.1)).mono le_top
  | zero => simpa using algebraMapSubalgebraOpens_4 (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem preimageIdentity_9 {M d : ℕ} (hM : 0 < M) {Γ Γ' : ContDiffOnContDiffOnOpensPermData g M}
    (h : Γ.equivPerm_13 = Γ'.equivPerm_13) {G : subalgebraOpens g} (hG : G ∈ submoduleSubalgebraOpens g M d) : Γ.preimageImpl G = Γ'.preimageImpl G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact ContDiffOnContDiffOnOpensPermData.preimageIdentity hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem gIdentity_40 {M d : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) :
    ∃ L : submoduleSubalgebraOpens g M d →ₗ[ℂ] submoduleSubalgebraOpens g M d,
      ∀ G F : submoduleSubalgebraOpens g M d, Γ.preimageImpl (G : subalgebraOpens g) = F → L F = G := by
  set P : submoduleSubalgebraOpens g M d →ₗ[ℂ] subalgebraOpens g := Γ.preimageImpl.toLinearMap ∘ₗ (submoduleSubalgebraOpens g M d).subtype
  have hP : Function.Injective P := Γ.injectivePreimage.comp Subtype.val_injective
  let p : Submodule ℂ (submoduleSubalgebraOpens g M d) := (LinearMap.range P).comap (submoduleSubalgebraOpens g M d).subtype
  let f : p →ₗ[ℂ] submoduleSubalgebraOpens g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((submoduleSubalgebraOpens g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F errInProof_15 => ?_⟩
  have hF : F ∈ p := ⟨G, errInProof_15⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, errInProof_15]

private theorem leRflBound_3 {m : arithmeticAbelianHeights g → ℤ} (hm : LeRflCondition m)
    (p : arithmeticAbelianHeights g) : |m p| ≤ leRfl_4 m := by
  have hdiag : ∀ j, 0 ≤ m (leRfl_7 j) := fun j => by
    have h := hm (leRfl_7 j)
    change 2 * |m (leRfl_7 j)| ≤ m (leRfl_7 j) + m (leRfl_7 j) at h
    linarith [abs_nonneg (m (leRfl_7 j)), le_abs_self (m (leRfl_7 j))]
  have hle : ∀ j, m (leRfl_7 j) ≤ leRfl_4 m := fun j =>
    Finset.single_le_sum (f := fun k => m (leRfl_7 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem finiteDimensionalLeCard_3 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ Fintype.card (arithmeticAbelianHeights g) := by
  classical
  have hM0Impl : 0 < M := hL.aIdentity
  obtain ⟨C, hC⟩ := fEqZero_20 hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (arithmeticAbelianHeights g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have hgateInProof : ∀ k : K, ∃ L : submoduleSubalgebraOpens g M d →ₗ[ℂ] submoduleSubalgebraOpens g M d, ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, Γ.equivPerm_13 = k →
      ∀ G F : submoduleSubalgebraOpens g M d, Γ.preimageImpl (G : subalgebraOpens g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : ContDiffOnContDiffOnOpensPermData g M, Γ.equivPerm_13 = k
    · obtain ⟨hLinearEquiv, hPowIdentity_195⟩ := hk
      obtain ⟨L, hL⟩ := gIdentity_40 (d := d) hLinearEquiv
      refine ⟨L, fun Γ hΓ G F errInProof_15 => hL G F ?_⟩
      rw [preimageIdentity_9 hM0Impl (hPowIdentity_195.trans hΓ.symm) G.2, errInProof_15]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L hgateInProof using hgateInProof
  let ι := K × (arithmeticAbelianHeights g → Set.Icc (-(T : ℤ)) T)
  let Φ : submoduleSubalgebraOpens g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    toFunCard M d (fun p => (i.2 p : ℤ)) ∘ₗ (submoduleSubalgebraOpens g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG errInProof_15 m hm => ?_
    by_cases hadm : LeRflCondition m
    · have htrImpl : leRfl_4 m ≤ (T : ℤ) := by
        have h1 : (leRfl_4 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have prodMulDistribHprod : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((leRflBound_3 hadm p).trans htrImpl)
      have monicInProof_37 : L Γ.equivPerm_13 F = ⟨G, hG⟩ := hgateInProof _ Γ rfl ⟨G, hG⟩ F errInProof_15
      have h0 := congr_fun hF (Γ.equivPerm_13, fun p => ⟨m p, prodMulDistribHprod p⟩)
      simpa [Φ, monicInProof_37] using h0
    · exact (submoduleSpanInduction_16 hM0Impl hG).valueEqZero_202 hM0Impl d hadm
  have : FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have hIccEqIco : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, hIccEqIco, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem finiteDimensionalLeCard_8 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ Fintype.card (arithmeticAbelianHeights g) := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => finiteDimensionalLeCard_3 (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
