module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement UpperHalfPlane Matrix CongruenceSubgroup MvPolynomial
open scoped MatrixGroups ModularForm Classical Manifold

namespace ModularFormGammaCondition_3

def elimInProof_43 {ι : Type} (k : ι → ℕ) : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]

noncomputable def elimModularForm_2 {ι : Type} (g : ι → ℍ → ℂ) (τ : ℍ) : ι ⊕ Fin 2 → ℂ :=
  Sum.elim (fun i => g i τ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]

theorem elimIdentity_102 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) (x : ℍ × ℂ) :
    elimModularForm k g j x = x.2 ^ elimInProof_43 k j * elimModularForm_2 g x.1 j := by
  rcases j with i | j
  · rfl
  · fin_cases j <;> rfl

theorem aevalEqEval_75 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (x : ℍ × ℂ) :
    aeval (elimModularForm k g) P x = eval (fun j => x.2 ^ elimInProof_43 k j * elimModularForm_2 g x.1 j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, elimIdentity_102]

theorem evalIdentity_410 {σ : Type} [Fintype σ] (wt : σ → ℕ) {Q : MvPolynomial σ ℂ}
    {w : ℕ} (hQ : Q.IsWeightedHomogeneous wt w) (μ : ℂ) (v : σ → ℂ) :
    eval (fun j => μ ^ wt j * v j) Q = μ ^ w * eval v Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight wt d = w := hQ (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, mul_comm (wt _)]
  ring

theorem rangeEqP_5 {σ : Type} (wt : σ → ℕ) (P : MvPolynomial σ ℂ) :
    ∑ m ∈ Finset.range (weightedTotalDegree wt P + 1), weightedHomogeneousComponent wt m P = P := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent wt P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hm ⊢
  by_contra h
  exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))


noncomputable def finrankLeCard {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (w : ℕ)
    (τ : ℍ) : ℂ :=
  eval (elimModularForm_2 g τ) (weightedHomogeneousComponent (elimInProof_43 k) w P)

theorem aevalEqRange_12 {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval (elimModularForm k g) P x = ∑ w ∈ Finset.range (weightedTotalDegree (elimInProof_43 k) P + 1),
      x.2 ^ w * finrankLeCard k g P w x.1 := by
  conv_lhs => rw [← rangeEqP_5 (elimInProof_43 k) P]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [aevalEqEval_75, evalIdentity_410 _
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
  rfl

theorem rangePolynomialEq {W : ℕ} {a b : ℕ → ℂ}
    (h : ∀ μ : ℂ, ∑ w ∈ Finset.range (W + 1), μ ^ w * a w = ∑ w ∈ Finset.range (W + 1), μ ^ w * b w)
    {w : ℕ} (hw : w ≤ W) : a w = b w := by
  have hp : (∑ v ∈ Finset.range (W + 1), Polynomial.C (a v - b v) * Polynomial.X ^ v : Polynomial ℂ) = 0 := by
    refine Polynomial.funext fun μ => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← sub_eq_zero.mpr (h μ), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff w) hp
  have hw' : w < W + 1 := by omega
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, hw', ite_true, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc

theorem denomIdentity_6 {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), arithmeticVariants_13 γ (aeval (elimModularForm k g) P) = aeval (elimModularForm k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) (τ : ℍ) :
    finrankLeCard k g P w (γ • τ) * denom γ τ ^ (-(w : ℤ)) = finrankLeCard k g P w τ := by
  by_cases hw : w ≤ weightedTotalDegree (elimInProof_43 k) P
  · refine rangePolynomialEq (a := fun v => finrankLeCard k g P v (γ • τ) * denom γ τ ^ (-(v : ℤ)))
      (b := fun v => finrankLeCard k g P v τ)
      (fun μ => ?_) hw
    have hμ := congrFun (hP γ) (τ, μ)
    simp only [arithmeticVariants_13] at hμ
    rw [aevalEqRange_12, aevalEqRange_12] at hμ
    rw [← hμ]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) = denom γ τ := by simp [denom]
    simp only [hden, div_pow, _root_.zpow_neg, zpow_natCast]
    ring
  · have hzeroImpl : weightedHomogeneousComponent (elimInProof_43 k) w P = 0 :=
      weightedHomogeneousComponent_eq_zero _ _ (by omega)
    simp [finrankLeCard, hzeroImpl]


theorem modularFormSLSlashApplyEq_2 {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), arithmeticVariants_13 γ (aeval (elimModularForm k g) P) = aeval (elimModularForm k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) : finrankLeCard k g P w ∣[(w : ℤ)] γ = finrankLeCard k g P w := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  exact denomIdentity_6 k g P hP γ w τ

theorem mDiffGtEval {N : ℕ} {ι : Type} {k : ι → ℕ} (g : ∀ i, ModularForm (Gamma N) (k i))
    (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) : MDiff (fun τ => eval (elimModularForm_2 (fun i => ⇑(g i)) τ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using mdifferentiable_const
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact (g i).holo'
    · fin_cases j
      · exact ModularForm.E₄.holo'
      · exact ModularForm.E₆.holo'

theorem isBoundedAtImInftyGtEval {N : ℕ} (hN : 1 ≤ N) {ι : Type} {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    IsBoundedAtImInfty (fun τ => eval (elimModularForm_2 (fun i => ⇑(g i)) τ) Q) := by
  have : NeZero N := ⟨by omega⟩
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact Filter.const_boundedAtFilter _ a
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact ModularFormClass.bdd_at_infty (g i)
    · fin_cases j
      · exact ModularFormClass.bdd_at_infty ModularForm.E₄
      · exact ModularFormClass.bdd_at_infty ModularForm.E₆

noncomputable def modularFormInProof_10 {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), arithmeticVariants_13 γ (aeval (elimModularForm k fun i => ⇑(g i)) P) =
      aeval (elimModularForm k fun i => ⇑(g i)) P) (w : ℕ) : ModularForm 𝒮ℒ w where
  toFun := finrankLeCard k (fun i => ⇑(g i)) P w
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ modularFormSLSlashApplyEq_2 k _ P hP γ w
  holo' := mDiffGtEval g _
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [modularFormSLSlashApplyEq_2 k _ P hP γ w]
    exact isBoundedAtImInftyGtEval hN g _

end ModularFormGammaCondition_3

theorem subalgebraAdjoinRangeEqRangeAeval : ModularFormGammaCondition_3 := by
  intro N ι _ k g hN F hF hinv
  rw [subalgebraInProof_54, Algebra.adjoin_range_eq_range_aeval] at hF
  obtain ⟨P, rfl⟩ := hF
  exact ⟨_, ModularFormGammaCondition_3.modularFormInProof_10 hN g P hinv,
    ModularFormGammaCondition_3.aevalEqRange_12 k _ P⟩

end Arithmetic.Variants.ModularFormHeights
