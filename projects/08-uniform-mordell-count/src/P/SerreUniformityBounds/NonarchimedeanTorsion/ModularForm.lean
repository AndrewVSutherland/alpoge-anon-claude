module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition5

@[expose] public section

namespace Corollaries.CuspFunctionAddCuspFunctionSmulTheory

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open Corollaries
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

lemma zModIdentity_45 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a b : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ a (zMod_13 ρ b φ) = zMod_13 ρ (a * b) φ := by
  funext x
  simp only [zMod_13, map_mul, Matrix.mul_apply]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma zModIdentity_46 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (d : ℂ) (x : Fin 3 → ZMod p) :
    zMod_13 ρ a (fun y => φ y * d) x = zMod_13 ρ a φ x * d := by
  simp only [zMod_13, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma powIdentity_181 (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (N : ℕ) :
    (f ^ N) ∣[(N : ℤ) * k] γ = (f ∣[k] γ) ^ N := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← _root_.zpow_mul]
  congr 2
  ring

lemma analyticAtEqQExpansion (N : ℕ) (F : ℍ → ℂ) (hF : AnalyticAt ℂ (cuspFunction N F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction N (F ^ (n + 1))) 0 ∧
      qExpansion N (F ^ (n + 1)) = qExpansion N F ^ (n + 1)
  | 0 => by simpa using hF
  | n + 1 => by
    obtain ⟨h1, h2⟩ := analyticAtEqQExpansion N F hF n
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul h1.continuousAt hF.continuousAt]
      exact h1.mul hF
    · rw [pow_succ, qExpansion_mul h1 hF, h2, ← pow_succ]

lemma analyticAtCuspFunction {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

lemma analyticAtCuspFunction_2 {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

lemma analyticAtCuspFunction_3 {N : ℝ} {f : ℍ → ℂ} (a : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) : AnalyticAt ℂ (cuspFunction N (a • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact analyticAt_const.smul hf

lemma powerSeriesIdentity_65 (c : ℕ → ℂ) (r : ℕ) (hc : ∀ m < r, c m = 0) :
    PowerSeries.mk c = PowerSeries.X ^ r * PowerSeries.mk fun m => c (m + r) := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact hc i (by omega)

lemma powerSeriesIdentity_40 (c : ℕ → ℂ) (r N : ℕ) (hc : ∀ m < r, c m = 0) :
    (PowerSeries.mk c ^ N).coeff (N * r) = c r ^ N ∧
      ∀ i < N * r, (PowerSeries.mk c ^ N).coeff i = 0 := by
  rw [powerSeriesIdentity_65 c r hc, mul_pow, ← pow_mul]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_comm r N, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Nat.mul_comm]; exact not_le.mpr hi)]

lemma powerSeriesIff_2 (R : Subring ℂ) (P : PowerSeries ℂ) :
    P ∈ (PowerSeries.map R.subtype).range ↔ ∀ m, P.coeff m ∈ R := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [PowerSeries.coeff_map]
    exact Subtype.property _
  · intro hP
    refine ⟨PowerSeries.mk fun m => (⟨P.coeff m, hP m⟩ : R), ?_⟩
    ext m
    simp

def subringInProof_152 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (hvImpl : IsNonarchimedean v) :
    Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hvImpl a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma oneIdentity_184 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {z : L}
    {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) : v z = 1 := by
  have h := congrArg v hz
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg z) hM).mp h

lemma subIdentity_121 {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hvImpl : IsNonarchimedean v) {a b : L} (h : v b < v a) : v (a - b) = v a := by
  apply le_antisymm
  · calc v (a - b) = v (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ max (v a) (v (-b)) := hvImpl _ _
      _ = v a := by rw [map_neg_eq_map]; exact max_eq_left h.le
  · by_contra hlt
    push Not at hlt
    have := hvImpl (a - b) b
    rw [sub_add_cancel] at this
    exact absurd this (not_le.mpr (max_lt hlt h))

lemma notZModNatCastEqZeroIff {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (huM : u ᵥ* M = c • u) (hWMemM : w ᵥ* M = -c • w) :
    ¬ (u 0 = 0 ∧ w 0 = 0) ∧ (M 1 0 = 0 → u 0 = 0 ∨ w 0 = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h2InProof_4 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have hu0 := congrFun huM 0
  have hu1 := congrFun huM 1
  have hw0 := congrFun hWMemM 0
  have hw1 := congrFun hWMemM 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hu0 hu1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw0 hw1
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun h10Impl => ?_⟩
  · have hPlaceIdentity_3 : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> simp [ha, h])
    have hw1Impl : w 1 ≠ 0 := fun h => hw (funext fun i => by fin_cases i <;> simp [hb, h])
    rw [ha, zero_mul, zero_add] at hu1
    rw [hb, zero_mul, zero_add] at hw1
    have e1 := mul_left_cancel₀ hPlaceIdentity_3 (hu1.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ hw1Impl (hw1.trans (mul_comm _ _))
    exact h2InProof_4 (by linear_combination e2 - e1)
  · by_contra hNeInProof
    push Not at hNeInProof
    rw [h10Impl, mul_zero, add_zero] at hu0 hw0
    have e1 := mul_left_cancel₀ hNeInProof.1 (hu0.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ hNeInProof.2 (hw0.trans (mul_comm _ _))
    exact h2InProof_4 (by linear_combination e2 - e1)

lemma powerSeriesEqCoeff (V : PowerSeries ℤ) (E : PowerSeries ℂ) :
    (PowerSeries.map (Int.castRingHom ℂ) V * E).coeff 0 = (V.coeff 0 : ℂ) * E.coeff 0 := by
  simp [PowerSeries.coeff_mul]

lemma powDivisibility_81 (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt d (by norm_num : 12 > 0)
  interval_cases hd : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]

lemma addDivisibility_3 (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => powDivisibility_81 d

noncomputable def powerSeries_56 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ k m : ℤ)

noncomputable def powerSeries_51 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ) : ℤ)

lemma powerSeriesIdentity_57 :
    12 * powerSeries_51 = 5 * powerSeries_56 3 + 7 * powerSeries_56 5 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [powerSeries_51, powerSeries_56]
  · simp only [powerSeries_51, powerSeries_56, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_mk, map_add, hm, ite_false]
    have := Nat.mul_div_cancel' (addDivisibility_3 m)
    exact_mod_cast this

lemma qExpansionEqPowerSeries : qExpansion 1 ModularForm.E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * powerSeries_56 3) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [powerSeries_56, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [powerSeries_56, hm, map_ofNat, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma qExpansionEqPowerSeries_2 : qExpansion 1 ModularForm.E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * powerSeries_56 5) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [powerSeries_56, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [powerSeries_56, hm, map_ofNat, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

noncomputable def modularFormInProof_5 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)

lemma qExpansionIdentity_2 : qExpansion 1 ModularForm.discriminant =
    (1728 : ℂ)⁻¹ • (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2) := by
  have hfunImpl : (ModularForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • modularFormInProof_5) := by
    funext τ
    simp only [modularFormInProof_5, FunLike.coe_smul, _root_.sub_apply, Pi.smul_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [hfunImpl, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [modularFormInProof_5, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma qExpansionEqPowerSeries_7 : ∃ D : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) ∧
        PowerSeries.constantCoeff D = 1 := by
  set NumberFieldIndepConditionCondition := powerSeries_56 3
  set NumberFieldFinrankCondition_7 := powerSeries_56 5
  set D : PowerSeries ℤ := powerSeries_51 + 100 * NumberFieldIndepConditionCondition ^ 2 + 8000 * NumberFieldIndepConditionCondition ^ 3 - 147 * NumberFieldFinrankCondition_7 ^ 2
  have hD : (1 + 240 * NumberFieldIndepConditionCondition) ^ 3 - (1 - 504 * NumberFieldFinrankCondition_7) ^ 2 = 1728 * D := by
    simp only [D]
    linear_combination (-144) * powerSeriesIdentity_57
  have hq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [qExpansionIdentity_2, qExpansionEqPowerSeries, qExpansionEqPowerSeries_2, ← map_pow, ← map_pow,
      ← map_sub, hD, map_mul, map_ofNat]
    ext m
    simp
  have h0 : PowerSeries.constantCoeff D = 0 := by
    have h := CuspFormClass.qExpansion_coeff_zero (F := CuspForm 𝒮ℒ 12) (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant, hq, PowerSeries.coeff_map] at h
    simpa using h
  obtain ⟨D1, hD1⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨D1, by rw [hq, hD1], ?_⟩
  have h1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [hq, hD1, PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul] at h1
  simpa using h1

lemma qExpansionEqPowerSeries_4 : ∃ A : PowerSeries ℤ,
    qExpansion 1 ModularForm.E₄ = PowerSeries.map (Int.castRingHom ℂ) A ∧
      PowerSeries.constantCoeff A = 1 := by
  refine ⟨_, qExpansionEqPowerSeries, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [powerSeries_56, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]

noncomputable def modularFormInProof_20 (r j : ℕ) :
    ModularForm 𝒮ℒ ((r : ℤ) * 12 + (j : ℤ) * 4) :=
  ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r).mul (ModularForm.E₄.pow j)

lemma modularFormIdentity_18 (r j : ℕ) (τ : ℍ) : modularFormInProof_20 r j τ =
    ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j := by
  simp [modularFormInProof_20, ModularForm.coe_pow]

lemma qExpansionEqPowerSeries_5 (r j : ℕ) : ∃ U : PowerSeries ℤ,
    qExpansion 1 (modularFormInProof_20 r j) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U) ∧
      PowerSeries.constantCoeff U = 1 := by
  obtain ⟨D, hD, hD1⟩ := qExpansionEqPowerSeries_7
  obtain ⟨A, hA, hA1⟩ := qExpansionEqPowerSeries_4
  refine ⟨D ^ r * A ^ j, ?_, by simp [hD1, hA1]⟩
  rw [modularFormInProof_20, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [show qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
    qExpansion 1 ModularForm.discriminant from rfl, hD, hA]
  simp only [map_mul, map_pow]
  ring

lemma periodicIdentity_12 (p : ℕ) (hp : 1 ≤ p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  push_cast
  field_simp

lemma analyticAtIdentity_13 (formHeightImpl : HasSumPeriodicCondition_2) (p : ℕ) (hp : 1 ≤ p) {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : ∃ g : ModularForm (Gamma p) k, ⇑g = ⇑f ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction p (⇑g ∣[k] γ)) 0 ∧ qExpansion p (⇑g ∣[k] γ) =
        PowerSeries.mk fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0 := by
  refine formHeightImpl p k (fun _ => ⇑f)
    (fun _ m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) hp ?_ ?_ ?_
  · intro _ τ
    have h1 := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext m
      simp only [Function.comp, Nat.dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      rw [pow_mul, periodicIdentity_12 p hp]
    · intro m hm
      have : ¬ p ∣ m := by
        rintro ⟨d, rfl⟩
        exact hm ⟨d, rfl⟩
      simp [this]
  · intro _ δ
    exact SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ δ)
      (MonoidHom.mem_range.mpr ⟨δ, rfl⟩)
  · intro _ _
    rfl

lemma powerSeriesIdentity_77 (p r : ℕ) (hp : 1 ≤ p) (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1) : ∃ V : PowerSeries ℤ,
      (PowerSeries.mk fun m => if p ∣ m then
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U)).coeff (m / p) else 0) =
        PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) ∧
      PowerSeries.constantCoeff V = 1 := by
  refine ⟨PowerSeries.mk fun m => if p ∣ m then U.coeff (m / p) else 0, ?_, ?_⟩
  · ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    by_cases hpmImpl : p ∣ m
    · obtain ⟨u, rfl⟩ := hpmImpl
      have hpu : p * u / p = u := Nat.mul_div_cancel_left _ (by omega)
      by_cases hruImpl : r ≤ u
      · have h1 : p * r ≤ p * u := Nat.mul_le_mul_left p hruImpl
        have h2 : p * u - p * r = p * (u - r) := (Nat.mul_sub p u r).symm
        simp [hpu, hruImpl, h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      · have h1 : ¬ p * r ≤ p * u := fun h => hruImpl (Nat.le_of_mul_le_mul_left h (by omega))
        simp [hpu, hruImpl, h1]
    · have hnd : ∀ h : p * r ≤ m, ¬ p ∣ m - p * r := fun h hd => hpmImpl (by
        have := Nat.dvd_add hd ⟨r, rfl⟩
        rwa [Nat.sub_add_cancel h] at this)
      by_cases h : p * r ≤ m
      · simp [hpmImpl, h, hnd h]
      · simp [hpmImpl, h]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_mk, dvd_zero, ite_true, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

lemma modularFormEqAnalyticAt (formHeightImpl : HasSumPeriodicCondition_2) (p r j : ℕ) (hp : 1 ≤ p) :
    ∃ (g : ModularForm (Gamma p) ((r : ℤ) * 12 + (j : ℤ) * 4)) (V : PowerSeries ℤ),
      (∀ τ, g τ = ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j) ∧
      PowerSeries.constantCoeff V = 1 ∧
      ∀ γ : SL(2, ℤ), AnalyticAt ℂ (cuspFunction p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ)) 0 ∧
        qExpansion p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ) =
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) := by
  obtain ⟨g, hg, hgq⟩ := analyticAtIdentity_13 formHeightImpl p hp (modularFormInProof_20 r j)
  obtain ⟨U, hU, extInProof⟩ := qExpansionEqPowerSeries_5 r j
  obtain ⟨V, hV, hV1⟩ := powerSeriesIdentity_77 p r hp U extInProof
  refine ⟨g, V, fun τ => by rw [hg, modularFormIdentity_18], hV1, fun γ => ⟨(hgq γ).1, ?_⟩⟩
  rw [(hgq γ).2, hU, hV]

end Corollaries.CuspFunctionAddCuspFunctionSmulTheory
