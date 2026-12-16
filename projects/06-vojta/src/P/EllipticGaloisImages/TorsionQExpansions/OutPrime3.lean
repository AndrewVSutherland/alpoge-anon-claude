module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesPeriodic
public import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic
public import P.EllipticGaloisImages.TorsionQExpansions.ModularFormGt
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesEqModularForm
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries3
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesMemSubring2
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesIdentity

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def powerSeries_22 (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def powerSeries_21 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * powerSeries_2 p v

private theorem corollariesInProof_50 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : HasSumPowerSeriesCondition p A f φ) (hfg : ∀ τ, f τ = g τ) : HasSumPowerSeriesCondition p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem negOneMulAlgebraMapGt {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : HasSumPowerSeriesCondition p A f φ) : HasSumPowerSeriesCondition p A (fun τ => -f τ) (-φ) := by
  refine corollariesInProof_50 ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.algebraMapInProof_6 (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem powerSeriesGt_3 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (hvImpl : v ≠ 0) :
    HasSumPowerSeriesCondition p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * periodPairWeierstrassP p v τ)
      (powerSeries_21 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (powerSeries_5 p v hvImpl).algebraMapInProof_6 (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [powerSeries_21, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem periodPairGt_4 (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (hvImpl : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : HasSumPowerSeriesCondition p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : HasSumPowerSeriesCondition p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : HasSumPowerSeriesCondition p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    HasSumPowerSeriesCondition p p (fun τ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ)
      (powerSeries_22 k e₄ e₆ d (powerSeries_21 p v)) := by
  have hp : 0 < p := (outInProof p).pos
  have hZImpl := powerSeriesGt_3 p v hvImpl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine corollariesInProof_50 (negOneMulAlgebraMapGt (((hd.mul hp h₄).mul hp h₆).mul hp hZImpl)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [corollariesInProof_2, periodPair_2, periodPairEqModularForm_2, periodPairEqModularForm_3, periodPairEqModularForm]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine corollariesInProof_50 ((hd.mul hp (h₄.pow hp 2)).mul hp (hZImpl.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [corollariesInProof_2, periodPair_2, periodPairEqModularForm_2, periodPairEqModularForm]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine corollariesInProof_50 (negOneMulAlgebraMapGt ((hd.mul hp h₆).mul hp (hZImpl.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [corollariesInProof_2, periodPair_2, periodPairEqModularForm_3, periodPairEqModularForm]
    push_cast
    norm_num
    field_simp
    ring

private theorem powerSeriesIff_3 {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem powerSeriesMemSubring_3 (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (hZImpl : ∀ n, PowerSeries.coeff n Z ∈ subringInProof_6 p) (n : ℕ) :
    PowerSeries.coeff n (powerSeries_22 k e₄ e₆ d Z) ∈ subringInProof_6 p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (subringInProof_6 p).subtype).range := fun e =>
    powerSeriesIff_3.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := powerSeriesIff_3.2 hZImpl
  revert n
  rw [← powerSeriesIff_3]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem powerSeriesIdentity_23 (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeries_22 k e₄ e₆ d Z) =
      powerSeries_22 k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [powerSeries_22, map_neg, map_mul, hi]
  | 1 => simp only [powerSeries_22, map_mul, map_pow, hi]
  | 2 => simp only [powerSeries_22, map_neg, map_mul, map_pow, hi]

private theorem powerSeriesIdentity_25 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeries_21 p v) = powerSeries_21 p ![s * v 0, v 1] := by
  have hζ : zModStdAddChar p ^ p = 1 := by
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((zModStdAddChar p ^ (v 0).val)⁻¹) = (zModStdAddChar p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [powerSeries_21, powerSeries_21, map_mul, PowerSeries.map_C, powerSeries_2, powerSeries_2,
    powerSeriesIdentity_11, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem outPrime_2 : PrimeZModCondition := by
  intro k p _ v hvImpl
  have hp : 0 < p := (outInProof p).pos
  obtain ⟨e₄, h₄⟩ := modularFormGt p hp
  obtain ⟨e₆, h₆⟩ := modularFormGt_2 p hp
  obtain ⟨d, -, hd⟩ := powerSeriesEqModularForm p hp
  have h := periodPairGt_4 k p v hvImpl e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (powerSeries_22 k e₄ e₆ d (powerSeries_21 p v)),
    powerSeriesMemSubring_3 k p e₄ e₆ d _ (fun n => ?_), h.mDiff hp, fun τ => h τ⟩
  rw [powerSeries_21, PowerSeries.coeff_C_mul]
  exact powerSeriesMemSubring p v hvImpl n

theorem outPrime_4 : PrimeZModCondition_5 := by
  intro k p _ v s σ β β' hvImpl hs hσ hβ hβ' n
  have hp : 0 < p := (outInProof p).pos
  obtain ⟨e₄, h₄⟩ := modularFormGt p hp
  obtain ⟨e₆, h₆⟩ := modularFormGt_2 p hp
  obtain ⟨d, -, hd⟩ := powerSeriesEqModularForm p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have h0Impl : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact hvImpl (funext fun i => by fin_cases i <;> simp [h0Impl, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), SummableExpCondition p p f γ →
      HasSumPowerSeriesCondition p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := HasSumPowerSeriesCondition.isomorphicImpl hp (toQ _ _ hβ) (periodPairGt_4 k p v hvImpl e₄ e₆ d h₄ h₆ hd)
  have e₂ := HasSumPowerSeriesCondition.isomorphicImpl hp (toQ _ _ hβ') (periodPairGt_4 k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← powerSeriesIdentity_25 p v s σ hσ, ← powerSeriesIdentity_23, PowerSeries.coeff_map]
  rfl

end Corollaries.GenElimCondition
