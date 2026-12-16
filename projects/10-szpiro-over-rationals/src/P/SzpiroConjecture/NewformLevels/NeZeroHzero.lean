module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup ModularForm Complex
open scoped MatrixGroups ModularForm Manifold

private noncomputable def corollariesInProof_370 (F : ℍ → ℂ) (h : ℕ) (j : ℤ) : ℍ → ℂ :=
  fun τ ↦ F (((j : ℝ) / h) +ᵥ τ)

private lemma denomIdentity_4 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (τ : ℍ) : f (g • τ) = f τ * denom g τ ^ 2 := by
  have h1 : (⇑f ∣[(2 : ℤ)] g) = ⇑f := by
    rw [SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hg)
  have h2 := congrFun h1 τ
  rw [SL_slash_apply] at h2
  have h3 : denom g τ ≠ 0 := denom_ne_zero _ _
  rw [← h2, mul_assoc, ← zpow_natCast, ← zpow_add₀ h3]
  simp

private lemma zModIntCastEqIntCastIffDvdSubEq_3 {M h : ℕ} [NeZero h] (f : CuspForm (Gamma0 M) 2) {j j' : ℤ}
    (hj : (j : ZMod h) = j') : corollariesInProof_370 f h j = corollariesInProof_370 f h j' := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hj
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hT : ModularGroup.T ^ t ∈ Gamma0 M := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  funext τ
  have key : ((j' : ℝ) / h) +ᵥ τ = ModularGroup.T ^ t • (((j : ℝ) / h) +ᵥ τ) := by
    rw [modular_T_zpow_smul, vadd_vadd]
    congr 1
    have : (j' : ℝ) = j + h * t := by exact_mod_cast (by linarith [ht] : j' = j + h * t)
    rw [this]
    field_simp
    ring
  simp only [corollariesInProof_370]
  rw [key, denomIdentity_4 f hT, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
  simp

private lemma powIdentity_724 {M h m : ℕ} (hM : M = h ^ 2 * m) (hh : h ≠ 0)
    (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) (j : ℤ) :
    corollariesInProof_370 f h j ∣[(2 : ℤ)] g = corollariesInProof_370 f h (j * g 1 1 ^ 2) := by
  obtain ⟨c₀, hc⟩ : (M : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  rw [hM] at hc
  push_cast at hc
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [hc] at hdetImpl
  let g' : SL(2, ℤ) := ⟨!![g 0 0 + h * m * c₀ * j,
    g 0 1 - g 1 1 * j * g 0 1 * h * m * c₀ - m * c₀ * j * (j * g 1 1 ^ 2);
    h ^ 2 * m * c₀, g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)], by
      rw [Matrix.det_fin_two_of]
      linear_combination (1 - h * m * c₀ * j * g 1 1) * hdetImpl⟩
  have hg' : g' ∈ Gamma0 M := by
    rw [Gamma0_mem]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hM]
    push_cast
    rw [show ((h : ZMod (h ^ 2 * m)) ^ 2 * m * c₀) = ((h ^ 2 * m : ℕ) : ZMod (h ^ 2 * m)) * c₀ by
      push_cast; ring, ZMod.natCast_self, zero_mul]
  funext τ
  have hCastNeZeroDistinct_5 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : denom g τ ≠ 0 := denom_ne_zero _ _
  have hDetIdentity_3 : ((g 0 0 : ℤ) : ℂ) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (h ^ 2 * m * c₀) = 1 := by
    exact_mod_cast hdetImpl
  have hcCImpl : ((g 1 0 : ℤ) : ℂ) = h ^ 2 * m * c₀ := by exact_mod_cast hc
  have hptImpl : ((j : ℝ) / h) +ᵥ (g • τ) = g' • ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_vadd]
    rw [ModularGroup.denom_apply] at hD
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
      eq_intCast] at hD ⊢
    push_cast at hD ⊢
    rw [hcCImpl] at hD ⊢
    have hD' : (h : ℂ) ^ 2 * m * c₀ * ((j * g 1 1 ^ 2 : ℂ) / h + τ) +
        (g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)) = h ^ 2 * m * c₀ * τ + g 1 1 := by
      field_simp
      ring
    rw [hD', eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    field_simp
    linear_combination (-(j : ℂ) * (g 1 1 : ℤ)) * hDetIdentity_3
  have hden : denom g' ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) = denom g τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_vadd]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rw [hcCImpl]
    field_simp
    ring
  rw [SL_slash_apply]
  simp only [corollariesInProof_370]
  rw [hptImpl, denomIdentity_4 f hg', hden, mul_assoc, ← zpow_natCast, ← zpow_add₀ hD]
  simp

private lemma zModEqCexp (h : ℕ) [NeZero h] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod h) = cexp (2 * Real.pi * Complex.I * n / h) := by
  simpa using ZMod.stdAddChar_coe (N := h) (n : ℤ)

private lemma periodicIdentity_4 (s : ℝ) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 ((s +ᵥ τ : ℍ) : ℂ) ^ n =
      cexp (2 * Real.pi * Complex.I * n * s) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
  simp only [Function.Periodic.qParam, coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zModIdentity_243 (a : ℕ → ℤ) (h : ℕ) [NeZero h] (x : ZMod h) (τ : ℍ) :
    zModPeriodic a h x (((1 : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x * zModPeriodic a h x τ := by
  simp only [zModPeriodic]
  rw [← tsum_mul_left]
  congr 1
  funext n
  split_ifs with hn
  · rw [periodicIdentity_4, ← hn, zModEqCexp]
    push_cast
    ring_nf
  · simp

private lemma zModIdentity_225 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2) (hf : QExpansionCoeffCondition f a) (x : ZMod h) :
    zModPeriodic a h x = fun τ ↦ (h : ℂ)⁻¹ *
      ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) * corollariesInProof_370 f h (i.val : ℤ) τ := by
  have : NeZero M := ⟨by omega⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (f τ) := by
    intro τ
    have := ModularForm.hasSum_qExpansion (h := 1) f one_pos (by simp) τ
    simpa [hf _] using this
  have hshift : ∀ (τ : ℍ) (i : ZMod h), HasSum (fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i))
      (corollariesInProof_370 f h (i.val : ℤ) τ) := by
    intro τ i
    convert hsum ((((i.val : ℤ) : ℝ) / h) +ᵥ τ) using 1
    swap
    · rfl
    funext n
    have hc : ZMod.stdAddChar ((n : ZMod h) * i) =
        cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) := by
      rw [← zModEqCexp]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [periodicIdentity_4, hc]
    have he : cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) =
        cexp (2 * Real.pi * Complex.I * n * ((((i.val : ℤ) : ℝ) / h : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [he]
    ring
  funext τ
  have coeffInProof_52 := (hasSum_sum (fun i (_ : i ∈ Finset.univ) ↦
    (hshift τ i).mul_left (ZMod.stdAddChar (-(x * i))))).mul_left (h : ℂ)⁻¹
  simp only [zModPeriodic]
  refine HasSum.tsum_eq ?_
  convert coeffInProof_52 using 1
  funext n
  have hchar : ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i)) =
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n *
        ∑ i : ZMod h, ZMod.stdAddChar (i * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring_nf
  rw [hchar, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma zModIdentity_282 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 2 ∣ M)
    (hf : CuspFormCondition a M) (x : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    zModPeriodic a h x ∣[(2 : ℤ)] g = zModPeriodic a h ((g 0 0 : ZMod h) ^ 2 * x) := by
  obtain ⟨f, hfaImpl⟩ := hf
  obtain ⟨m, hm⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have sumBound : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans ⟨h * m, by push_cast [hm]; ring⟩ h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [hdetImpl]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  have key : ∀ j : ℤ, ∀ τ : ℍ, corollariesInProof_370 f h j (g • τ) * denom g τ ^ (-(2 : ℤ)) =
      corollariesInProof_370 f h (j * g 1 1 ^ 2) τ := by
    intro j τ
    have := congrFun (powIdentity_724 hm hh f hg j) τ
    rwa [SL_slash_apply] at this
  funext τ
  rw [SL_slash_apply, zModIdentity_225 hM1 f hfaImpl, zModIdentity_225 hM1 f hfaImpl]
  simp only [Finset.mul_sum, Finset.sum_mul]
  let D : (ZMod h)ˣ := ⟨(g 1 1 : ZMod h) ^ 2, (g 0 0 : ZMod h) ^ 2,
    by rw [← mul_pow, mul_comm, sumBound, one_pow], by rw [← mul_pow, sumBound, one_pow]⟩
  refine Fintype.sum_equiv (Units.mulRight D) _ _ (fun i ↦ ?_)
  rw [mul_assoc, mul_assoc, key, zModIntCastEqIntCastIffDvdSubEq_3 f (j' := ((i * (g 1 1 : ZMod h) ^ 2).val : ℤ))
    (by simp)]
  simp only [Units.mulRight_apply, D]
  congr 3
  linear_combination (x * i * ((g 0 0 : ZMod h) * (g 1 1 : ZMod h) + 1)) * sumBound

private lemma addIdentity_816 (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

private lemma denomEqAdd_2 (g : SL(2, ℤ)) (z : ℂ) : denom g z = (g 1 0 : ℂ) * z + g 1 1 := by
  simp [denom]

private lemma powIdentity_744 (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0)
    (hE : K * H ^ 2 * m * (z + 1 / H) + 1 ≠ 0) :
    (z + 1 / H) / (K * H ^ 2 * m * (z + 1 / H) + 1) =
      1 / H + ((1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + -(K * m)) /
        (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) := by
  have hW : -(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m) =
      (K * H ^ 2 * m * (z + 1 / H) + 1) / (K * H ^ 2 * m * z + 1) := by
    field_simp
    ring
  rw [hW, div_div_eq_mul_div, add_mul, mul_assoc (1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2),
    div_mul_cancel₀ z hD,
    div_add_div _ _ hH hE, div_eq_div_iff hE (mul_ne_zero hH hE)]
  field_simp
  ring

private lemma powIdentity_1113 (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0) :
    K * H ^ 2 * m * (z + 1 / H) + 1 =
      (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) *
        (K * H ^ 2 * m * z + 1) := by
  field_simp
  ring

private lemma matrixIdentity_1259 (N : ℕ) :
    (matrixDetFinTwo N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma powEqMul_18 (N k : ℕ) : matrixDetFinTwo N ^ k = matrixDetFinTwo (k * N) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matrixIdentity_1259]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixIdentity_1259, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
    ring

private lemma zModIdentity_237 {M h : ℕ} [NeZero h] (hM : h ^ 3 ∣ M) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (k : ZMod h) :
    matrixDetFinTwo (M / h) ^ k.val * g *
        (matrixDetFinTwo (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹ ∈ Gamma0 M ∧
      (((matrixDetFinTwo (M / h) ^ k.val * g *
        (matrixDetFinTwo (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹) 0 0 : ℤ) : ZMod h) =
        (g 0 0 : ZMod h) := by
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN]
  set k' := ((g 0 0 : ZMod h) ^ 2 * k).val with hk'
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c₀, hc⟩ : ((h ^ 3 * m : ℕ) : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have h0 : ((h : ℕ) : ZMod h) = 0 := ZMod.natCast_self h
  have hd : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [hdetImpl]; simp
    rw [hc] at this
    push_cast at this
    simpa [h0] using this
  have hkeyImpl : ((h : ℕ) : ℤ) ∣ (k.val : ℤ) * g 0 0 - (k' : ℤ) * g 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination (-(k * (g 0 0 : ZMod h))) * hd
  obtain ⟨e, he⟩ := hkeyImpl
  simp only [powEqMul_18, Gamma0_mem]
  constructor
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨e + c₀ - k.val * k' * h * m * g 0 1, ?_⟩
    simp [matrixIdentity_1259, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
    simp only [ZMod.natCast_val] at he
    push_cast at hc
    linear_combination ((h : ℤ) ^ 2 * m) * he + hc
  · simp [matrixIdentity_1259, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]

private def matrixDetFinTwo_4 (h m k : ℤ) : SL(2, ℤ) :=
  ⟨!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m); -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m],
    by simp [Matrix.det_fin_two]; ring⟩

private lemma powEqZMod_7 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : CuspFormCondition a M) (x : ZMod h) (k : ℕ) (τ : ℍ) :
    (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k)) (((1 : ℝ) / h) +ᵥ τ) =
      ZMod.stdAddChar x * (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k)) τ := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN, powEqMul_18]
  set γ := matrixDetFinTwo (k * (h ^ 2 * m)) with hγ
  set w := matrixDetFinTwo_4 h m k with hw
  have hWMemM : w ∈ Gamma0 (h ^ 3 * m) := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-((k : ℤ) ^ 2 * m), by simp [w, matrixDetFinTwo_4]; ring⟩
  have hw0 : ((w 0 0 : ℤ) : ZMod h) = 1 := by
    simp [w, matrixDetFinTwo_4]
  have hIsWeightedHomogeneousGtOne : ∀ y : ℍ, zModPeriodic a h x (w • y) = zModPeriodic a h x y * denom w y ^ 2 := by
    intro y
    have := congrFun (zModIdentity_282 hM1 hM2 hf x hWMemM) y
    rw [hw0, one_pow, one_mul, SL_slash_apply] at this
    have hd := denom_ne_zero w y
    rw [← this, mul_assoc, ← zpow_natCast, ← zpow_add₀ hd]
    norm_num
  have hγ' : ∀ i j, (γ i j : ℂ) = ((!![1, 0; ((k * (h ^ 2 * m) : ℕ) : ℤ), 1] :
      Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) := fun i j ↦ by rw [hγ, matrixIdentity_1259]
  have hw' : ∀ i j, (w i j : ℂ) = ((!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m);
      -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) :=
    fun i j ↦ rfl
  have hH : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : (k : ℂ) * h ^ 2 * m * τ + 1 ≠ 0 := by
    have := denom_ne_zero γ τ
    rw [denomEqAdd_2, hγ', hγ'] at this
    simpa [mul_assoc] using this
  have hE : (k : ℂ) * h ^ 2 * m * ((τ : ℂ) + 1 / h) + 1 ≠ 0 := by
    have := denom_ne_zero γ (((1 : ℝ) / h) +ᵥ τ)
    rw [denomEqAdd_2, hγ', hγ', coe_vadd] at this
    simpa [mul_assoc, add_comm] using this
  have hden : denom γ (((1 : ℝ) / h) +ᵥ τ) = denom w ((γ • τ : ℍ) : ℂ) * denom γ τ := by
    rw [denomEqAdd_2, denomEqAdd_2, denomEqAdd_2, addIdentity_816, coe_vadd]
    simp only [hγ', hw']
    have := powIdentity_1113 k h m τ hH hD
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at this ⊢
    push_cast at this ⊢
    linear_combination this
  have hptImpl : γ • (((1 : ℝ) / h) +ᵥ τ) = ((1 : ℝ) / h) +ᵥ (w • (γ • τ)) := by
    apply UpperHalfPlane.ext
    rw [addIdentity_816, coe_vadd, coe_vadd, addIdentity_816, addIdentity_816]
    simp only [hγ', hw', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    have := powIdentity_744 k h m τ hH hD hE
    linear_combination this
  rw [SL_slash_apply, SL_slash_apply, hptImpl, zModIdentity_243, hIsWeightedHomogeneousGtOne, hden]
  have h1 := denom_ne_zero γ τ
  have h2 := denom_ne_zero w (γ • τ)
  simp only [zpow_neg, zpow_two, mul_inv]
  field_simp

private def MDiffIsZeroAtImInftyCondition (φ : ℍ → ℂ) : Prop :=
  MDiff φ ∧ ∀ g : SL(2, ℤ), IsZeroAtImInfty (φ ∣[(2 : ℤ)] g)

private lemma cuspFormCoeTranslateDvd {M : ℕ} [NeZero M] (f : CuspForm (Gamma1 M) 2)
    (γ : SL(2, ℤ)) : MDiffIsZeroAtImInftyCondition (⇑f ∣[(2 : ℤ)] γ) := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [← CuspForm.coe_translate]
    exact ModularFormClass.holo _
  · rw [← SlashAction.slash_mul]
    exact CuspFormClass.zero_at_infty_slash f _

private lemma sumMembership_64 {ι : Type*} (s : Finset ι) (φ : ι → ℍ → ℂ)
    (hφ : ∀ i ∈ s, MDiffIsZeroAtImInftyCondition (φ i)) : MDiffIsZeroAtImInftyCondition (∑ i ∈ s, φ i) := by
  refine Finset.sum_induction φ MDiffIsZeroAtImInftyCondition (fun u v hu hvImpl ↦ ⟨hu.1.add hvImpl.1, fun g ↦ ?_⟩)
    ⟨?_, fun g ↦ ?_⟩ hφ
  · rw [SlashAction.add_slash]
    exact (hu.2 g).add (hvImpl.2 g)
  · exact mdifferentiable_const
  · rw [SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _

private lemma constSmulSLSmulSlash {φ : ℍ → ℂ} (c : ℂ) (hφ : MDiffIsZeroAtImInftyCondition φ) :
    MDiffIsZeroAtImInftyCondition (c • φ) :=
  ⟨hφ.1.const_smul c, fun g ↦ by rw [SL_smul_slash]; exact (hφ.2 g).smul c⟩

private lemma qExpansionEqZero_2 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : ZModCuspFormCondition) (hf : CuspFormCondition a M) (x : ZMod h) (k n : ℕ)
    (hn : (n : ZMod h) ≠ x) :
    (qExpansion 1 (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k))).coeff n = 0 := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  set G := zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k) with hG
  have evalRingHomInProof_6 : MDiffIsZeroAtImInftyCondition G := by rw [hG, ← hg]; exact cuspFormCoeTranslateDvd g _
  have t2SpaceInProof_4 : MDiff G := evalRingHomInProof_6.1
  have hbdd : IsBoundedAtImInfty G := by
    have := evalRingHomInProof_6.2 1
    rw [SlashAction.slash_one] at this
    exact this.boundedAtFilter
  have hstepImpl : ∀ (j : ℕ) (τ : ℍ),
      G (((j : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x ^ j * G τ := by
    intro j
    induction j with
    | zero => intro τ; simp
    | succ j ih =>
      intro τ
      have e : (((j + 1 : ℕ) : ℝ) / h) +ᵥ τ = ((1 : ℝ) / h) +ᵥ (((j : ℝ) / h) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1; push_cast; ring
      rw [e, hG, powEqZMod_7 hM1 hM hf x k, ← hG, ih, pow_succ]; ring
  have listHeightLog : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hper : Function.Periodic (G ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have := hstepImpl h τ
    rw [div_self listHeightLog, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul] at this
    exact this
  have hsum := fun τ : ℍ ↦ hasSum_qExpansion (f := G) one_pos hper t2SpaceInProof_4 hbdd τ
  set c := fun m : ℕ ↦ (qExpansion 1 G).coeff m
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 (((1 : ℝ) / h +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ * ZMod.stdAddChar (1 : ZMod h) := by
    intro τ
    have := ZMod.stdAddChar_coe (N := h) 1
    push_cast at this
    rw [this, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add,
      UpperHalfPlane.coe_vadd]
    congr 1
    push_cast
    ring
  have hsum' : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (ZMod.stdAddChar (-x) * ZMod.stdAddChar (m : ZMod h) *
      c m) • Function.Periodic.qParam 1 τ ^ m) (G τ) := by
    intro τ
    have h1 := (hsum ((1 : ℝ) / h +ᵥ τ)).mul_left (ZMod.stdAddChar (-x))
    have h2 : ZMod.stdAddChar (-x) * G ((1 : ℝ) / h +ᵥ τ) = G τ := by
      have := hstepImpl 1 τ
      rw [Nat.cast_one, pow_one] at this
      rw [this, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
        one_mul]
    rw [h2] at h1
    convert h1 using 2 with m
    rw [hq, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, smul_eq_mul,
      smul_eq_mul]
    ring
  have hClosedBallEqBy := analyticAt_cuspFunction_zero one_pos hper t2SpaceInProof_4 hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hClosedBallEqBy hsum').hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos hClosedBallEqBy hsum).hasFPowerSeriesAt
  have huniq : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) * c n = c n := by
    simpa using congr_arg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)
  have hNeInProof : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) ≠ 1 := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := h)),
      Ne, ZMod.injective_stdAddChar.eq_iff]
    intro h0
    exact hn (by linear_combination h0)
  have : (ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) - 1) * c n = 0 := by
    rw [sub_mul, one_mul, huniq, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hNeInProof)

private lemma neZeroUnfold_2 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : ZModCuspFormCondition) (hf : CuspFormCondition a M) (t : ZMod h) :
    MDiffIsZeroAtImInftyCondition (zModStdAddChar_8 a M h t) := by
  have : NeZero M := ⟨by omega⟩
  unfold zModStdAddChar_8
  refine sumMembership_64 _ _ fun x _ ↦ sumMembership_64 _ _ fun k _ ↦
    constSmulSLSmulSlash _ ?_
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  rw [← hg]
  exact cuspFormCoeTranslateDvd g _

private lemma dvdTransPowDvdPowEq {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : CuspFormCondition a M) (t : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    zModStdAddChar_8 a M h t ∣[(2 : ℤ)] g = zModStdAddChar_8 a M h t := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  have sumBound : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_pow_self h (by norm_num)) hM)) h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [hdetImpl]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  set A : (ZMod h)ˣ := ⟨(g 0 0 : ZMod h) ^ 2, (g 1 1 : ZMod h) ^ 2,
    by rw [← mul_pow, sumBound, one_pow], by rw [← mul_pow, mul_comm, sumBound, one_pow]⟩ with hA
  have term : ∀ (x : (ZMod h)ˣ) (k : ZMod h),
      (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k.val)) ∣[(2 : ℤ)] g =
        zModPeriodic a h ((A * x : (ZMod h)ˣ) : ZMod h) ∣[(2 : ℤ)]
          (matrixDetFinTwo (M / h) ^ (((A : ZMod h) * k).val)) := by
    intro x k
    obtain ⟨hmem, h00Impl⟩ := zModIdentity_237 hM hg k
    set v := matrixDetFinTwo (M / h)
    set matrixValuationSubring := v ^ k.val * g * (v ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹
    have hprodImpl : v ^ k.val * g = matrixValuationSubring * v ^ (((g 0 0 : ZMod h) ^ 2 * k).val) := by
      simp [matrixValuationSubring]
    rw [← SlashAction.slash_mul, hprodImpl, SlashAction.slash_mul,
      zModIdentity_282 hM1 hM2 hf _ hmem, h00Impl]
    simp [hA]
  unfold zModStdAddChar_8
  simp only [SlashAction.sum_slash, SL_smul_slash, term]
  refine Fintype.sum_equiv (Equiv.mulLeft A) _ _ (fun x ↦ ?_)
  refine Fintype.sum_equiv (Units.mulLeft A) _ _ (fun k ↦ ?_)
  simp only [Equiv.coe_mulLeft, Units.mulLeft_apply]
  congr 3
  simp only [mul_inv_rev, Units.val_mul]
  rw [mul_comm (A : ZMod h) k]
  have : ((A⁻¹ : (ZMod h)ˣ) : ZMod h) * (A : ZMod h) = 1 := by simp
  have hA0Impl : (A : ZMod h) = (g 0 0 : ZMod h) ^ 2 := rfl
  rw [hA0Impl] at this
  linear_combination (t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) * this

theorem neZeroHzero : CorollariesCondition_416 := by
  intro hres a M h _ hM1 hM hf
  refine ⟨fun x k n hn ↦ qExpansionEqZero_2 hM1 hM hres hf x k n hn, fun t ↦ ?_⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨differentiableAtGtTop, hzeroImpl⟩ := neZeroUnfold_2 hM1 hM hres hf t
  refine ⟨⟨⟨zModStdAddChar_8 a M h t, ?_⟩, differentiableAtGtTop, ?_⟩, rfl⟩
  · intro γ hγ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
    exact dvdTransPowDvdPowEq hM1 hM hf t hg
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
    obtain ⟨g, rfl⟩ := hc
    rw [OnePoint.IsZeroAt.smul_iff, OnePoint.isZeroAt_infty_iff]
    exact hzeroImpl g

end Corollaries
