module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LangCondition_2
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.UltrafilterLogDerivatives

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem notIsNonarchimedean (v : InfinitePlace F) : ¬ IsNonarchimedean v.1 := by
  intro h
  have h2 := h 1 1
  have e2 : v.1 ((1 : F) + 1) = 2 := by
    have h2' := v.map_natCast 2
    rw [Nat.cast_ofNat] at h2'
    rw [one_add_one_eq_two]
    exact h2'
  have e1 : v.1 (1 : F) = 1 := map_one v.1
  rw [e2, e1, max_self] at h2
  norm_num at h2

private theorem isNonarchimedeanInProof_5 (v : FinitePlace F) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

private theorem oneBound_13 (v : FinitePlace F) (n : ℕ) : v.1 (n : F) ≤ 1 :=
  (isNonarchimedeanInProof_5 v).apply_natCast_le_one (by simp) (map_one v.1)

private theorem valuePos_157 (v : FinitePlace F) {n : ℕ} (hn : n ≠ 0) : 0 < v.1 (n : F) :=
  v.1.pos (Nat.cast_ne_zero.mpr hn)
def placeAbsoluteValue_2 : Place F → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr v => v.1

def evalIff (g : ℕ) : Place F → ℚ
  | .inl _ => (g.factorial : ℚ)⁻¹
  | .inr _ => g.factorial

theorem evalIffEqFactorial (g : ℕ) (w : Place F) : evalIff g w = g.factorial ∨ evalIff g w = (g.factorial : ℚ)⁻¹ := by
  cases w with
  | inl _ => exact Or.inr rfl
  | inr _ => exact Or.inl rfl

theorem evalIffLeOne_2 (w : Place F) (g : ℕ) (x : F) (hx : w.norm x ≤ w.bound (factorial g)) :
    placeAbsoluteValue_2 w (x * (evalIff g w : F)) ≤ 1 := by
  have hpos : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  cases w with
  | inl v =>
    have hn : v.1 (g.factorial : F) = g.factorial := v.map_natCast _
    simp only [Place.norm, Place.bound, Arithmetic.CompleteVarieties.factorial, PNat.mk_coe] at hx
    change v.1 x ^ v.mult ≤ max (v.1 (g.factorial : F) ^ v.mult) (v.1 (g.factorial : F) ^ v.mult)⁻¹ at hx
    rw [hn] at hx
    have h1 : (1 : ℝ) ≤ (g.factorial : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast g.factorial_pos)
    have hmax : max ((g.factorial : ℝ) ^ v.mult) ((g.factorial : ℝ) ^ v.mult)⁻¹ = (g.factorial : ℝ) ^ v.mult :=
      max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)
    rw [hmax, pow_le_pow_iff_left₀ (v.1.nonneg x) hpos.le InfinitePlace.mult_ne_zero] at hx
    change v.1 (x * (((g.factorial : ℚ)⁻¹ : ℚ) : F)) ≤ 1
    rw [map_mul, Rat.cast_inv, Rat.cast_natCast, map_inv₀, hn, mul_inv_le_iff₀ hpos, one_mul]
    exact hx
  | inr v =>
    simp only [Place.norm, Place.bound, Arithmetic.CompleteVarieties.factorial, PNat.mk_coe] at hx
    change v.1 x ≤ max (v.1 (g.factorial : F)) (v.1 (g.factorial : F))⁻¹ at hx
    have hle := oneBound_13 v g.factorial
    have hp := valuePos_157 v g.factorial_ne_zero
    rw [max_eq_right (hle.trans (one_le_inv₀ hp |>.mpr hle))] at hx
    change v.1 (x * (((g.factorial : ℚ)) : F)) ≤ 1
    rw [map_mul, Rat.cast_natCast]
    calc v.1 x * v.1 (g.factorial : F) ≤ (v.1 (g.factorial : F))⁻¹ * v.1 (g.factorial : F) :=
          mul_le_mul_of_nonneg_right hx hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'

theorem oneLeBound_5 (w : Place F) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (x : F)
    (h : placeAbsoluteValue_2 w (N : F) ≤ evalNeTop (placeAbsoluteValue_2 w) M * placeAbsoluteValue_2 w x) :
    1 ≤ w.bound (factorial M) * w.norm x := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMkCoe : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases w with
  | inl v =>
    change v.1 (N : F) ≤ evalNeTop v.1 M * v.1 x at h
    have aevalInProof_81 : v.1 (N : F) = N := v.map_natCast N
    simp only [evalNeTop, notIsNonarchimedean v, ↓reduceIte, aevalInProof_81] at h
    simp only [Place.norm, Place.bound, Arithmetic.CompleteVarieties.factorial, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F) ^ v.mult) (v.1 (M.factorial : F) ^ v.mult)⁻¹ * v.1 x ^ v.mult
    have hZInProof : v.1 (M.factorial : F) = M.factorial := v.map_natCast _
    rw [hZInProof]
    have hM : (M : ℝ) ≤ M.factorial := by exact_mod_cast Nat.self_le_factorial M
    have hM0Impl : (0 : ℝ) ≤ M := by positivity
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) ≤ ((M : ℝ) * v.1 x) ^ v.mult := one_le_pow₀ (hN1.trans h)
      _ = (M : ℝ) ^ v.mult * v.1 x ^ v.mult := mul_pow _ _ _
      _ ≤ (M.factorial : ℝ) ^ v.mult * v.1 x ^ v.mult :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0Impl hM _) (pow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _)
  | inr v =>
    change v.1 (N : F) ≤ evalNeTop v.1 M * v.1 x at h
    simp only [evalNeTop, isNonarchimedeanInProof_5 v, ↓reduceIte, one_mul] at h
    simp only [Place.norm, Place.bound, Arithmetic.CompleteVarieties.factorial, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F)) (v.1 (M.factorial : F))⁻¹ * v.1 x
    have hp := valuePos_157 v M.factorial_ne_zero
    have hdivImpl : v.1 (M.factorial : F) ≤ v.1 (N : F) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.1.nonneg _) (oneBound_13 v k)
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) = (v.1 (M.factorial : F))⁻¹ * v.1 (M.factorial : F) := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (v.1 (M.factorial : F))⁻¹ * v.1 x :=
          mul_le_mul_of_nonneg_left (hdivImpl.trans h) (inv_nonneg.mpr hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end Arithmetic.CompleteVarieties.LangCondition_2
