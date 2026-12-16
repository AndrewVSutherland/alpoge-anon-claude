module

public import P.Framework.TensorValuations.LiouvilleFlats.FillSignType

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace IntegralAccTheory

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem castProdAbsProd {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(tensorPower n x z : ℝ)| ≤ M ^ n := by
  simp only [tensorPower, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem expNonneg_3 (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem cardLeExp_7 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem expBound_50 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [cardLeExp_7 hX, cardLeExp_7 hY]

omit [DecidableEq V] in
theorem mulBoundInProof_100 {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end IntegralAccTheory

namespace TensorValuation.CondSuccCondition

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem ofIsomorphicEquiv_2 {l : ℕ} (H : F.CondSuccCondition (tensorPower l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.CondSuccCondition (tensorPower l (ArithmeticProofFramework.tensorKroneckerProduct x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (labelledTensor b y)) := by
  have := (H.kroneckerMapEqTrace (hb.finrankEqSubmodule l) (IntegralAccTheory.castProdAbsProd hβ l)).intermediateFieldGt (S := tensorPower l (ArithmeticProofFramework.tensorKroneckerProduct x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [tensorPower, ArithmeticProofFramework.tensorKroneckerProduct, prod_mul_distrib]
  rwa [F.pow] at this

theorem mvPolynomialIdentity_6 {m r l ϱ : ℕ} (H : F.CondSuccCondition (tensorPower m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.CondSuccCondition (tensorPower l (tensorPower ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (labelledTensor x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.kroneckerMapEqTrace (hx.finrankEqSubmodule r) (IntegralAccTheory.castProdAbsProd hM r)).intermediateFieldGt (S := tensorPower l (tensorPower ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [tensorPower, ArithmeticProofFramework.tensorKroneckerProduct, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

theorem accCard_2 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : SignTypeCardCondition θ acc J S x)
    (H : ∀ θ', F.CondSuccCondition x y θ' δ h s) :
    F.CondSuccCondition S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hZImpl⟩ := hS
  simpa only [Fintype.card_fin] using CondSuccCondition.mprInProof (x := S) (fun j => (H (2 ^ k j)⁻¹).cardInProof_7 (A j))
    (H θ).valueNonneg_3 fun z => by simpa only [inv_mul_eq_div] using hZImpl z

end TensorValuation.CondSuccCondition

end ArithmeticProofFramework
