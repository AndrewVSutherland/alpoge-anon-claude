module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma subgroupMembership_9 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma hasSumPeriodic {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := subgroupMembership_9 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma uniqueEq_2 {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : QExpansionCoeffCondition f a) (hg : QExpansionCoeffCondition g a) (τ : ℍ) :
    f τ = g τ :=
  (hasSumPeriodic f a hf τ).unique (hasSumPeriodic g a hg τ)

private lemma gamma0MemMem (N : ℕ) : matrixDetFinTwo N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [matrixDetFinTwo]

private lemma mulDivCancelExactModCEq {M p : ℕ} (hM : 1 ≤ M) (hPDvdM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : CorollariesCondition_16 f)
    (hinv : ∀ τ : ℍ, f (matrixDetFinTwo (M / p) • τ) =
      denom (matrixDetFinTwo (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have hMulIdentity_526 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' hPDvdM).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at hPDvdM
    omega
  have hM0Impl : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have cardInProof_128 : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos cardInProof_128 (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at cardInProof_128; simp at cardInProof_128)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have hMulIdentity_466 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (matrixDetFinTwo c) u = c * u + 1 := by
    have h1 : (matrixDetFinTwo c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [matrixDetFinTwo]
    have h2 : (matrixDetFinTwo c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [matrixDetFinTwo]
    simp [denom, h1, h2]
  have hA0Impl : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have hValueNonpos_2 : ((matrixDetFinTwo c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [matrixDetFinTwo]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with hvdef
  have hSubIdentity_49 : (v : ℂ) = τ - 1 / p := by
    rw [hvdef, coe_vadd]; push_cast; ring
  have hv0Impl : (v : ℂ) ≠ 0 := v.ne_zero
  have mvPolynomialCastRingHom_6 : ((c : ℂ) * u + 1) * τ = v := by
    rw [hSubIdentity_49, hMulIdentity_466]
    field_simp
    rw [hMulIdentity_526]
    field_simp
    ring
  have hcoordEach : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [hMulIdentity_466]; field_simp)
  have NumberFieldLamCondition : f (matrixDetFinTwo c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [hValueNonpos_2, ← mvPolynomialCastRingHom_6]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [hMulIdentity_466]; field_simp)
  have S : f (matrixDetFinTwo c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← NumberFieldLamCondition, S, hcoordEach, ← mvPolynomialCastRingHom_6]; ring
  exact mul_left_cancel₀ (by simp [hw0, hM0Impl, hv0Impl]) key

theorem denomUniqueEq : CuspFormPrimeConditionCondition := by
  intro M f a hM hfaImpl ha1Impl hfr
  refine ⟨hM, ⟨f, hfaImpl⟩, fun p hp hPDvdM ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (matrixDetFinTwo (M / p) • τ) =
      denom (matrixDetFinTwo (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [uniqueEq_2 f g a hfaImpl hga, uniqueEq_2 f g a hfaImpl hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (gamma0MemMem _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := mulDivCancelExactModCEq hM hPDvdM f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := hasSumPeriodic f a hfaImpl ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (subgroupMembership_9 M) hsum 1
  rw [hfaImpl 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast ha1Impl
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end Corollaries
