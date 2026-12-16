module
public import P.ThetaIntegralModels.SiegelModularForms.FEqZero
public import P.ThetaIntegralModels.SiegelModularForms.TsumEqHm
public import P.ThetaIntegralModels.SiegelModularForms.HfFderiv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem leRflHdiag {m : arithmeticAbelianHeights g → ℤ} (hm : LeRflCondition m) (p : arithmeticAbelianHeights g) :
    |m p| ≤ leRfl_4 m := by
  have hdiag : ∀ j, 0 ≤ m (leRfl_7 j) := fun j => by
    have h := hm (leRfl_7 j)
    change 2 * |m (leRfl_7 j)| ≤ m (leRfl_7 j) + m (leRfl_7 j) at h
    linarith [abs_nonneg (m (leRfl_7 j)), le_abs_self (m (leRfl_7 j))]
  have hle : ∀ j, m (leRfl_7 j) ≤ leRfl_4 m := fun j =>
    Finset.single_le_sum (f := fun k => m (leRfl_7 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem leRflBound (D B : ℕ) :
    {q : {q : ℕ × (arithmeticAbelianHeights g → ℤ) | LeRflCondition q.2} |
      q.1.1 ≤ D ∧ leRfl_4 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : arithmeticAbelianHeights g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((leRflHdiag hm p).trans hB)⟩

private theorem leRflIdentity (m m' : arithmeticAbelianHeights g → ℤ) :
    leRfl_4 (m + m') = leRfl_4 m + leRfl_4 m' := by
  simp [leRfl_4, Finset.sum_add_distrib]

private theorem expIdentity_54 (M d d' : ℕ) (m m' : arithmeticAbelianHeights g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    expInProof_22 M (d + d') (m + m') x = expInProof_22 M d m x * expInProof_22 M d' m' x := by
  simp only [expInProof_22, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem mulEqZero_63 {M : ℕ} (hM : 0 < M) {F G : subalgebraOpens g} (hF : LeRflOpensCondition ⊤ M F)
    (hG : LeRflOpensCondition ⊤ M G) {B : ℤ} (h : ∀ d m, leRfl_4 m < B → toFunCard M d m F = 0) :
    ∀ d m, leRfl_4 m < B → toFunCard M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, submoduleExpIdentity_5, prodApply, powIdentity_7, -, hIsLocalRingEqIdeal, hPowIdentity_989, hMvPolynomialEqZero⟩ := hG
  let S : Set (ℕ × (arithmeticAbelianHeights g → ℤ)) := {q | LeRflCondition q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + submoduleExpIdentity_5 i.2 ≤ D ∧ leRfl_4 (i.1.1.2 + prodApply i.2) ≤ B}.Finite := by
    intro D B
    refine ((leRflBound D B).prod (hPowIdentity_989 D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := leRflNonneg q.2
    have h2 := leRflNonneg (hIsLocalRingEqIdeal j)
    rw [leRflIdentity] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : opensInProof g,
      HasSum (fun i : S × J => toFunCard M i.1.1.1 i.1.1.2 F * powIdentity_7 i.2 *
        expInProof_22 M (i.1.1.1 + submoduleExpIdentity_5 i.2) (i.1.1.2 + prodApply i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖toFunCard M i.1.1.1 i.1.1.2 F * powIdentity_7 i.2 *
        expInProof_22 M (i.1.1.1 + submoduleExpIdentity_5 i.2) (i.1.1.2 + prodApply i.2) x.1‖ := by
    intro x
    obtain ⟨hstalk, hFn⟩ := hF.normGt_2 hM x
    obtain ⟨hEvalNeZero, hPolynomialDvdG⟩ := hMvPolynomialEqZero x
    have hsupp : Function.support
        (fun q : ℕ × (arithmeticAbelianHeights g → ℤ) => toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra hqS
      refine hq ?_
      change toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1 = 0
      rw [hF.valueEqZero_202 hM q.1 hqS, zero_mul]
    let submoduleZMod_2 : S → ℂ := fun q => toFunCard M q.1.1 q.1.2 F * expInProof_22 M q.1.1 q.1.2 x.1
    let subgroupNormSq : J → ℂ := fun j => powIdentity_7 j * expInProof_22 M (submoduleExpIdentity_5 j) (prodApply j) x.1
    have hHasSumEqHasSumSubtypeIffOfSupport : HasSum submoduleZMod_2 (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr hstalk
    have hSummableEqSubtype : Summable fun q => ‖submoduleZMod_2 q‖ := hFn.subtype S
    have htermImpl : ∀ i : S × J, toFunCard M i.1.1.1 i.1.1.2 F * powIdentity_7 i.2 *
        expInProof_22 M (i.1.1.1 + submoduleExpIdentity_5 i.2) (i.1.1.2 + prodApply i.2) x.1 =
        toFunCard M i.1.1.1 i.1.1.2 F * expInProof_22 M i.1.1.1 i.1.1.2 x.1 *
          (powIdentity_7 i.2 * expInProof_22 M (submoduleExpIdentity_5 i.2) (prodApply i.2) x.1) := by
      intro i
      rw [expIdentity_54]
      ring
    have hmul : HasSum (fun i : S × J => toFunCard M i.1.1.1 i.1.1.2 F * expInProof_22 M i.1.1.1 i.1.1.2 x.1 *
        (powIdentity_7 i.2 * expInProof_22 M (submoduleExpIdentity_5 i.2) (prodApply i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := submoduleZMod_2) (g := subgroupNormSq) hHasSumEqHasSumSubtypeIffOfSupport hEvalNeZero (summable_mul_of_summable_norm (f := submoduleZMod_2) (g := subgroupNormSq) hSummableEqSubtype hPolynomialDvdG)
    have hnorm : Summable fun i : S × J => ‖toFunCard M i.1.1.1 i.1.1.2 F * expInProof_22 M i.1.1.1 i.1.1.2 x.1 *
        (powIdentity_7 i.2 * expInProof_22 M (submoduleExpIdentity_5 i.2) (prodApply i.2) x.1)‖ := Summable.mul_norm (f := submoduleZMod_2) (g := subgroupNormSq) hSummableEqSubtype hPolynomialDvdG
    have hvImpl : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [htermImpl, hvImpl]
    exact ⟨hmul, hnorm⟩
  rw [sumIdentity_70 (I := S × J) hM (fun i => (i.1.2 : LeRflCondition i.1.1.2).add (hIsLocalRingEqIdeal i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := leRflNonneg (hIsLocalRingEqIdeal i.2)
    have htrImpl := leRflIdentity i.1.1.2 (prodApply i.2)
    rw [hm] at htrImpl
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem valueEqZero_358 {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g} {d : ℕ}
    (hF : LeRflOpensCondition ⊤ M F) (hd : MatrixOpensCondition d F) {d' : ℕ} (h : d' ≠ d) (m : arithmeticAbelianHeights g → ℤ) :
    toFunCard M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with submoduleInProof_696
  have hptImpl : ∀ v : ℝ × (arithmeticAbelianHeights g → ℝ), subalgebraElimExp M d' m F v =
      exp (c * v.1) * (f (matrixInProof_68 (elimExp ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, elimExpMembership v⟩
    have fIdentity : subalgebraInProof_12.castSuccEqLast F (elimExp v) = F.1 ⟨elimExp v, elimExpMembership v⟩ :=
      subalgebraInProof_12.subalgebraIdentity F ⟨_, elimExpMembership v⟩
    have hexpImpl : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, submoduleInProof_696]
      congr 1
      ring
    rw [subalgebraElimExp, fIdentity, hx, hexpImpl]
    have hb : matrixInProof_68 (elimExp v) = matrixInProof_68 (elimExp ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (matrixInProof_68 (elimExp v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), submoduleInProof_696]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [toFunCard, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [hptImpl]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : arithmeticAbelianHeights g → ℝ =>
      f (matrixInProof_68 (elimExp ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end Arithmetic.AbelianHeights
