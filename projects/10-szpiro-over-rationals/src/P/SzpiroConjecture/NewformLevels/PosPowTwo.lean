module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

namespace Corollaries

open AbcStatement UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma hasSumPeriodic {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : QExpansionCoeffCondition f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  convert ModularForm.hasSum_qExpansion f one_pos h1 τ using 2 with n
  rw [hf n]

private noncomputable def upperHalfPlaneDivNatCastIm (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (((τ : ℂ) + i) / p) (by
    rw [Complex.div_natCast_im]
    simpa using div_pos τ.im_pos (Nat.cast_pos.mpr hp))

private lemma addIdentity_771 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    (upperHalfPlaneDivNatCastIm p hp i τ : ℂ) = ((τ : ℂ) + i) / p := rfl

private lemma periodicEqExp_5 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (upperHalfPlaneDivNatCastIm p hp i τ) =
      exp (2 * Real.pi * Complex.I * τ / p) * exp (2 * Real.pi * Complex.I / p) ^ i := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, addIdentity_771]
  congr 1
  push_cast
  field_simp

private lemma rangeEqPeriodic (p : ℕ) (hp : 0 < p) (τ : ℍ) (n : ℕ) :
    ∑ i ∈ Finset.range p, Function.Periodic.qParam 1 (upperHalfPlaneDivNatCastIm p hp i τ) ^ n =
      if p ∣ n then p * Function.Periodic.qParam 1 τ ^ (n / p) else 0 := by
  have hζ : IsPrimitiveRoot (exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne'
  simp_rw [periodicEqExp_5, mul_pow, ← Finset.mul_sum, ← pow_mul, mul_comm _ n, pow_mul]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have h1 : exp (2 * Real.pi * Complex.I / p) ^ (p * m) = 1 := by
      rw [pow_mul, hζ.pow_eq_one, one_pow]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.mul_div_cancel_left m hp]
    rw [mul_comm, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    field_simp
    push_cast
    ring
  · have hNeInProof : exp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h ↦ hn (hζ.pow_eq_one_iff_dvd n |>.mp h)
    rw [geom_sum_eq hNeInProof, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

private lemma rangeEqMul_17 {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hf : QExpansionCoeffCondition f a)
    (p : ℕ) (hp : 0 < p) (e : ℤ) (he : ∀ n, a (p * n) = e * a n) (τ : ℍ) :
    ∑ i ∈ Finset.range p, f (upperHalfPlaneDivNatCastIm p hp i τ) = p * e * f τ := by
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.range p) ↦
    hasSumPeriodic hf (upperHalfPlaneDivNatCastIm p hp i τ)
  simp_rw [← Finset.mul_sum, rangeEqPeriodic] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun x y h ↦ Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff] at hsum
  · have h2 : HasSum (fun m ↦ (p * e : ℂ) * ((a m : ℂ) * Function.Periodic.qParam 1 τ ^ m))
        (p * e * f τ) := (hasSumPeriodic hf τ).mul_left _
    refine hsum.unique (h2.congr_fun fun m ↦ ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left m hp, he]
    push_cast
    ring
  · intro n hn
    have : ¬ p ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]

private lemma addNeZero_35 (p m : ℕ) (τ : ℍ) : (p : ℂ) * m * τ + 1 ≠ 0 := by
  intro h
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_im, mul_zero, zero_mul, add_zero] at himImpl
  have hreImpl := congrArg Complex.re h
  rcases mul_eq_zero.mp himImpl with hpmImpl | hOneBound_46
  · simp [hpmImpl] at hreImpl
  · exact τ.im_pos.ne' hOneBound_46

private def matrixDetFinTwoOf_2 (p m i : ℕ) : SL(2, ℤ) :=
  ⟨!![1 + (i : ℤ) * p * m, -((i : ℤ) ^ 2 * m); (p : ℤ) ^ 2 * m, 1 - (i : ℤ) * p * m], by
    simp only [Matrix.det_fin_two_of]
    ring⟩

private lemma powMembership_51 (p m i : ℕ) : matrixDetFinTwoOf_2 p m i ∈ Gamma0 (p ^ 2 * m) := by
  have h : (((p ^ 2 * m : ℕ) : ℤ) : ZMod (p ^ 2 * m)) = 0 := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_self _
  rw [Gamma0_mem]
  simpa [matrixDetFinTwoOf_2] using h

private lemma mulIdentity_1235 (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    matrixDetFinTwoOf_2 p m i • upperHalfPlaneDivNatCastIm p hp i τ =
      upperHalfPlaneDivNatCastIm p hp i (matrixDetFinTwo (p * m) • τ) := by
  ext
  rw [coe_specialLinearGroup_apply, addIdentity_771, addIdentity_771,
    coe_specialLinearGroup_apply]
  simp only [matrixDetFinTwoOf_2, matrixDetFinTwo, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hd := addNeZero_35 p m τ
  have h1 : (p : ℂ) ^ 2 * m * (((τ : ℂ) + i) / p) + (1 - i * p * m) = p * m * τ + 1 := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

private lemma denomIdentity_3 (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    denom (matrixDetFinTwoOf_2 p m i) (upperHalfPlaneDivNatCastIm p hp i τ) = denom (matrixDetFinTwo (p * m)) τ := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
  simp [matrixDetFinTwoOf_2, matrixDetFinTwo, addIdentity_771]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp
  ring

private lemma mulEqDenom {p m : ℕ} (hp : 0 < p) {f : CuspForm (Gamma0 (p ^ 2 * m)) 2}
    {a : ℕ → ℤ} (hf : QExpansionCoeffCondition f a) {e : ℤ} (he0 : e ≠ 0) (he : ∀ n, a (p * n) = e * a n)
    (τ : ℍ) : f (matrixDetFinTwo (p * m) • τ) = denom (matrixDetFinTwo (p * m)) τ ^ (2 : ℤ) * f τ := by
  have htermImpl : ∀ i, f (upperHalfPlaneDivNatCastIm p hp i (matrixDetFinTwo (p * m) • τ)) =
      denom (matrixDetFinTwo (p * m)) τ ^ (2 : ℤ) * f (upperHalfPlaneDivNatCastIm p hp i τ) := by
    intro i
    rw [← mulIdentity_1235 p m i hp τ,
      SlashInvariantForm.slash_action_eqn_SL'' f (powMembership_51 p m i),
      denomIdentity_3]
  have h := rangeEqMul_17 hf p hp e he (matrixDetFinTwo (p * m) • τ)
  simp_rw [htermImpl, ← Finset.mul_sum, rangeEqMul_17 hf p hp e he τ] at h
  have hpe : (p : ℂ) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Int.cast_ne_zero.mpr he0)
  apply mul_left_cancel₀ hpe
  rw [← h]
  ring

private def subgroupInProof_94 (f : ℍ → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | f ∣[(2 : ℤ)] γ = f}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [SlashAction.slash_mul, hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma subgroupBound_8 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Gamma0 M ≤ subgroupInProof_94 f := by
  intro γ hγ
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
  ext τ
  rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ, mul_comm,
    ← mul_assoc, ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

private lemma mulMemSubgroup_8 {p m : ℕ} (hp : 0 < p)
    {f : CuspForm (Gamma0 (p ^ 2 * m)) 2} {a : ℕ → ℤ} (hf : QExpansionCoeffCondition f a) {e : ℤ} (he0 : e ≠ 0)
    (he : ∀ n, a (p * n) = e * a n) : matrixDetFinTwo (p * m) ∈ subgroupInProof_94 f := by
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetFinTwo (p * m) = f
  ext τ
  rw [ModularForm.SL_slash_apply, mulEqDenom hp hf he0 he, mul_comm, ← mul_assoc,
    ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

public theorem posPowTwo : CorollariesCondition_284 := by
  intro powLePowRight_3 coeUnitOfCoprime a M p e hp hIsLeastSubsetS he0 he hsq
  obtain ⟨m, rfl⟩ := hsq
  obtain ⟨hM, ⟨f, hf⟩, hminImpl⟩ := hIsLeastSubsetS
  have hp0 := hp.pos
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hM
  have hdivImpl : p ^ 2 * m / p = p * m := by
    rw [pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp0]
  refine hminImpl p hp (Dvd.intro (p * m) (by ring)) ?_
  rw [hdivImpl]
  refine powLePowRight_3 (p ^ 2 * m) (p * m) f a hM (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hm))
    hf fun γ hγ ↦ ?_
  rw [← coeUnitOfCoprime (p * m) p hp, show p * (p * m) = p ^ 2 * m by ring] at hγ
  exact sup_le (subgroupBound_8 f)
    (Subgroup.zpowers_le.mpr (mulMemSubgroup_8 hp0 hf he0 he)) hγ

end Corollaries
