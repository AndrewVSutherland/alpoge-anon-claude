module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.WeierstrassPEqPow
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def corollariesInProof_15 (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma mulEqAdd_47 (g : SL(2, ℤ)) (τ : ℍ) :
    corollariesInProof_15 g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ corollariesInProof_15 g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : corollariesInProof_15 g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [corollariesInProof_15] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, corollariesInProof_15]
  exact mul_div_cancel₀ _ hf

private lemma detIdentity_20 {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma periodPairIff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (periodPair_3 (g • τ)).lattice ↔ corollariesInProof_15 g τ * x ∈ (periodPair_3 τ).lattice := by
  obtain ⟨key, hf⟩ := mulEqAdd_47 g τ
  have hdetImpl : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := detIdentity_20 g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = corollariesInProof_15 g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [corollariesInProof_15] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = corollariesInProof_15 g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [corollariesInProof_15] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * hdetImpl

private lemma zModEqElimCexp_2 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (periodPair_3 τ).lattice, corollariesInProof_15 g τ *
      elimCexp p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = elimCexp p v τ + ℓ := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
  obtain ⟨key, -⟩ := mulEqAdd_47 g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have hdetImpl : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := detIdentity_20 g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * hdetImpl
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * hdetImpl
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (outInProof p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [elimCexp, corollariesInProof_15, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem zModEqPow (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    periodPairWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      corollariesInProof_15 g τ ^ 2 * periodPairWeierstrassP p v τ := by
  obtain ⟨-, hf⟩ := mulEqAdd_47 g τ
  obtain ⟨evalEqNatDegree, -, -⟩ := weierstrassPEqPow (periodPair_3 τ) (periodPair_3 (g • τ)) _ hf
    (periodPairIff g τ)
  obtain ⟨ℓ, hℓ, h⟩ := zModEqElimCexp_2 p g v τ
  rw [periodPairWeierstrassP, periodPairWeierstrassP, evalEqNatDegree, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem periodPairIdentity_2 (g : SL(2, ℤ)) (τ : ℍ) :
    periodPair_6 (g • τ) = corollariesInProof_15 g τ ^ 4 * periodPair_6 τ ∧
      periodPair_8 (g • τ) = corollariesInProof_15 g τ ^ 6 * periodPair_8 τ ∧
      periodPair_5 (g • τ) = corollariesInProof_15 g τ ^ 12 * periodPair_5 τ := by
  obtain ⟨-, hf⟩ := mulEqAdd_47 g τ
  obtain ⟨-, h₂, h₃⟩ := weierstrassPEqPow (periodPair_3 τ) (periodPair_3 (g • τ)) _ hf
    (periodPairIff g τ)
  have h₄ : periodPair_6 (g • τ) = corollariesInProof_15 g τ ^ 4 * periodPair_6 τ := by
    rw [periodPair_6, periodPair_6, h₂]; ring
  have h₆ : periodPair_8 (g • τ) = corollariesInProof_15 g τ ^ 6 * periodPair_8 τ := by
    rw [periodPair_8, periodPair_8, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [periodPair_5, periodPair_5, h₄, h₆]
  ring

theorem corollariesInProof_71 : PrimeZModCondition_13 := by
  intro p _ g v τ
  exact zModEqPow p g v τ

theorem powNeZeroFinCases : PrimeZModCondition_2 := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := mulEqAdd_47 g τ
  obtain ⟨h₄, h₆, hΔ⟩ := periodPairIdentity_2 g τ
  have hPowNePowNeZero_6 : corollariesInProof_15 g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [periodPair_2]
  · rw [zModEqPow, h₄, h₆, hΔ]
    generalize corollariesInProof_15 g τ = f at hPowNePowNeZero_6 ⊢
    rw [show f ^ 4 * periodPair_6 τ * (f ^ 6 * periodPair_8 τ) * (f ^ 2 * periodPairWeierstrassP p v τ) =
        f ^ 12 * (periodPair_6 τ * periodPair_8 τ * periodPairWeierstrassP p v τ) by ring, mul_div_mul_left _ _ hPowNePowNeZero_6]
  · rw [zModEqPow, h₄, hΔ]
    generalize corollariesInProof_15 g τ = f at hPowNePowNeZero_6 ⊢
    rw [show (f ^ 4 * periodPair_6 τ) ^ 2 * (f ^ 2 * periodPairWeierstrassP p v τ) ^ 2 =
        f ^ 12 * (periodPair_6 τ ^ 2 * periodPairWeierstrassP p v τ ^ 2) by ring, mul_div_mul_left _ _ hPowNePowNeZero_6]
  · rw [zModEqPow, h₆, hΔ]
    generalize corollariesInProof_15 g τ = f at hPowNePowNeZero_6 ⊢
    rw [show f ^ 6 * periodPair_8 τ * (f ^ 2 * periodPairWeierstrassP p v τ) ^ 3 =
        f ^ 12 * (periodPair_8 τ * periodPairWeierstrassP p v τ ^ 3) by ring, mul_div_mul_left _ _ hPowNePowNeZero_6]

end Corollaries.GenElimCondition
