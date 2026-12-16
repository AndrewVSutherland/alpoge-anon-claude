module

public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma hasSumPeriodic_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : QExpansionCoeffCondition f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def upperHalfPlaneDivNatCastIm_2 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def wittVectorTeichmuller_7 (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma periodicIdentity_18 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (upperHalfPlaneDivNatCastIm_2 p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, upperHalfPlaneDivNatCastIm_2, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma periodicIdentity_19 (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma periodicIdentity_11 (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (wittVectorTeichmuller_7 p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, wittVectorTeichmuller_7, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma rangeIdentity_264 (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma injectiveInProof_161 (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma valueEqZero_1410 (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma hasSumMemRange_4 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm_2 p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (upperHalfPlaneDivNatCastIm_2 p hp τ j)) := fun j _ ↦ by
    simpa [periodicIdentity_18] using hasSumPeriodic_2 f a hf (upperHalfPlaneDivNatCastIm_2 p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm_2 p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, rangeIdentity_264 p hp n]
    split_ifs <;> ring
  rw [← (injectiveInProof_161 p hp).hasSum_iff (valueEqZero_1410 p _)] at hF
  convert hF using 1
  funext m
  simp [periodicIdentity_19 p hp]

private lemma hasSumDvdPeriodic_2 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (wittVectorTeichmuller_7 p hp τ)) := by
  rw [← (injectiveInProof_161 p hp).hasSum_iff (valueEqZero_1410 p _)]
  convert hasSumPeriodic_2 f a hf (wittVectorTeichmuller_7 p hp τ) using 1
  funext k
  simp [periodicIdentity_11, Nat.mul_div_cancel_left k hp]

private lemma rangeEqMul_18 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm_2 p hp τ j) =
      p * (e * f τ - p * f (wittVectorTeichmuller_7 p hp τ)) := by
  have h2 := (((hasSumPeriodic_2 f a hf τ).mul_left (e : ℂ)).sub
    ((hasSumDvdPeriodic_2 hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (hasSumMemRange_4 hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma denomEqAdd (N : ℕ) (τ : ℍ) :
    denom (matrixDetFinTwo N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [matrixDetFinTwo]

private lemma gamma0MemMem_2 (N : ℕ) : matrixDetFinTwo N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [matrixDetFinTwo]

private lemma mulEqPow_50 {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (hmat : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (matrixDetFinTwo (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (upperHalfPlaneDivNatCastIm_2 p hp (matrixDetFinTwo (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (upperHalfPlaneDivNatCastIm_2 p hp τ r) := by
  have mulIdentity_22 := congrFun (congrFun hmat 0) 0
  have hPermIdentity := congrFun (congrFun hmat 0) 1
  have subNeZero := congrFun (congrFun hmat 1) 0
  have e11 := congrFun (congrFun hmat 1) 1
  simp [matrixDetFinTwo, Matrix.mul_apply, Fin.sum_univ_two] at mulIdentity_22 hPermIdentity subNeZero e11
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← denomEqAdd]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have hSecondIdentity_3 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast subNeZero.symm
    have hSecondIdentity_4 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast e11
    push_cast
    linear_combination τ * hSecondIdentity_3 - hSecondIdentity_4
  have hMulIdentityIdentity_5 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast mulIdentity_22.symm
  have hSecondIdentity_5 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast hPermIdentity
  have hvImpl : ((matrixDetFinTwo (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [matrixDetFinTwo]
  have hptImpl : δ • upperHalfPlaneDivNatCastIm_2 p hp τ r = upperHalfPlaneDivNatCastIm_2 p hp (matrixDetFinTwo (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [upperHalfPlaneDivNatCastIm_2, coe_mk, hvImpl]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have hc2Impl : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ hc2Impl, div_left_inj' hc2Impl]
    linear_combination τ * hMulIdentityIdentity_5 - hSecondIdentity_5
  rw [← hptImpl, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [upperHalfPlaneDivNatCastIm_2, coe_mk]
  rw [hden]
  norm_cast

private lemma rangeIdentity_218 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : PrimeEquivCondition) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm_2 p hp.pos (matrixDetFinTwo (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm_2 p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (matrixDetFinTwo (p * K)) (gamma0MemMem_2 _)
  have hByIdentity_23 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (gamma0MemMem_2 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (upperHalfPlaneDivNatCastIm_2 p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ mulEqPow_50 hp.pos f τ i (ρ i) (δ i) (hByIdentity_23 i) (hδ i).2

private lemma posIdentity_2 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : QExpansionCoeffCondition f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : PrimeEquivCondition)
    (τ : ℍ) :
    f (wittVectorTeichmuller_7 p hp.pos (matrixDetFinTwo (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (wittVectorTeichmuller_7 p hp.pos τ) := by
  have E1Impl := rangeEqMul_18 hp.pos f a hf e hrec (matrixDetFinTwo (p * K) • τ)
  have E2 := rangeEqMul_18 hp.pos f a hf e hrec τ
  have E3 := rangeIdentity_218 hp f hU τ
  have SubPairwiseCondition : f (matrixDetFinTwo (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (gamma0MemMem_2 _), denomEqAdd]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination E1Impl - E3 - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * SubPairwiseCondition

private lemma fIdentity_58 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : QExpansionCoeffCondition f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : PrimeEquivCondition) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetFinTwo K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (matrixDetFinTwo K) σ
  rw [denomEqAdd] at hd
  have h1 : wittVectorTeichmuller_7 p hp.pos (matrixDetFinTwo (p * K) • upperHalfPlaneDivNatCastIm_2 p hp.pos σ 0) = matrixDetFinTwo K • σ := by
    ext
    simp only [wittVectorTeichmuller_7, upperHalfPlaneDivNatCastIm_2, coe_mk, coe_specialLinearGroup_apply]
    simp [matrixDetFinTwo]
    field_simp
  have h2 : wittVectorTeichmuller_7 p hp.pos (upperHalfPlaneDivNatCastIm_2 p hp.pos σ 0) = σ := by
    ext
    simp only [wittVectorTeichmuller_7, upperHalfPlaneDivNatCastIm_2, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (upperHalfPlaneDivNatCastIm_2 p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [upperHalfPlaneDivNatCastIm_2, coe_mk]
    push_cast
    field_simp
    simp
  have h := posIdentity_2 hp f a hf e hrec hU (upperHalfPlaneDivNatCastIm_2 p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, denomEqAdd, zpow_neg, zpow_two]
  field_simp

theorem posOfNeZeroDvdMulRight : CorollariesCondition_292 := by
  intro powLePowRight_3 coeUnitOfCoprime hU a M p e hp hL hrec hPDvdM
  obtain ⟨K, rfl⟩ := hPDvdM
  obtain ⟨hM1, ⟨f, hf⟩, hminImpl⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply hminImpl p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine powLePowRight_3 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hvImpl : matrixDetFinTwo K ∈ S := fIdentity_58 hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr hvImpl)
  rw [coeUnitOfCoprime K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end Corollaries
