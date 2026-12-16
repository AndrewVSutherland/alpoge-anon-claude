module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFunIdentity
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence
open MvPowerSeries _root_.Corollaries.EllipticTranscendence.IsSymmSndFDerivAtOfOmegaFderivClmTheory

namespace SubringInjectiveCondition

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem coeffEqFactorial_3 (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (supportMemIdeal x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (partialDerivFun 0)^[μ 0] ((partialDerivFun 1)^[μ 1] f) x := rfl

theorem constantCoeffIdentity_7 (x : Fin 2 → ℂ) : constantCoeff (supportMemIdeal x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeffEqFactorial_3]

theorem symEqElim (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) (x : Fin 2 → ℂ) : supportMemIdeal x (f + g) = supportMemIdeal x f + supportMemIdeal x g := by
  ext μ
  rw [map_add, coeffEqFactorial_3, coeffEqFactorial_3, coeffEqFactorial_3, powEqAntidiagonal hf hg, powEqAntidiagonal (powMembership_15 hf 1 _) (powMembership_15 hg 1 _)]
  simp [mul_add]

theorem symMapSmulEq (hf : f ∈ polynomialEqEval_2) (c : ℂ) (x : Fin 2 → ℂ) : supportMemIdeal x (c • f) = c • supportMemIdeal x f := by
  ext μ
  rw [map_smul, coeffEqFactorial_3, coeffEqFactorial_3, partialDerivFunIdentity_2 hf, partialDerivFunIdentity_2 (powMembership_15 hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem partialDerivFunEqPderiv_2 (hf : f ∈ polynomialEqEval_2) (x : Fin 2 → ℂ) (i : Fin 2) :
    supportMemIdeal x (partialDerivFun i f) = pderiv i (supportMemIdeal x f) := by
  ext μ
  rw [coeff_pderiv, coeffEqFactorial_3, coeffEqFactorial_3]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, partialDerivFunIdentity_4 hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (partialDerivFun 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem finsuppClear {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem coeffIdentity_332 (F : subringInProof_51 ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem partialDerivFunEqZero_2 (i : Fin 2) : partialDerivFun i 0 = 0 := partialDerivFunEqZero 0 i

theorem qEqZero_5 (x : Fin 2 → ℂ) : supportMemIdeal x 0 = 0 := by
  ext μ
  rw [coeffEqFactorial_3, Function.iterate_fixed (partialDerivFunEqZero_2 1), Function.iterate_fixed (partialDerivFunEqZero_2 0)]
  simp

theorem coordIdentity (x : Fin 2 → ℂ) : supportMemIdeal x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← partialDerivFunEqPderiv_2 (one_mem polynomialEqEval_2), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, partialDerivFunEqZero,
      qEqZero_5, pderiv_one]
  · rw [constantCoeffIdentity_7, map_one]
    rfl

theorem chartMatrixLe (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) (x : Fin 2 → ℂ) : supportMemIdeal x (f * g) = supportMemIdeal x f * supportMemIdeal x g := by
  suffices h : ∀ μ f g, f ∈ polynomialEqEval_2 → g ∈ polynomialEqEval_2 → coeff μ (supportMemIdeal x (f * g)) = coeff μ (supportMemIdeal x f * supportMemIdeal x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine finsuppClear (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeffIdentity_7,
      constantCoeffIdentity_7, constantCoeffIdentity_7]
    rfl
  · rw [coeffIdentity_332, coeffIdentity_332, ← partialDerivFunEqPderiv_2 (mul_mem hf hg), partialDerivFunIdentity_3 hf hg,
      symEqElim (mul_mem (partialDerivFunMembership hf i) hg) (mul_mem hf (partialDerivFunMembership hg i)), map_add,
      ih _ _ (partialDerivFunMembership hf i) hg, ih _ _ hf (partialDerivFunMembership hg i), Derivation.leibniz, ← partialDerivFunEqPderiv_2 hf,
      ← partialDerivFunEqPderiv_2 hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (supportMemIdeal x f * _)), mul_comm (supportMemIdeal x g)]

def toFunEquiv (x : Fin 2 → ℂ) : polynomialEqEval_2 →ₐ[ℂ] subringInProof_51 ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => supportMemIdeal x f
      map_add' := fun f g => symEqElim f.2 g.2 x
      map_smul' := fun c f => symMapSmulEq f.2 c x }
    (coordIdentity x) fun f g => chartMatrixLe f.2 g.2 x

theorem addIdentity_944 (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : supportMemIdeal x (fun z => f (z + y)) = supportMemIdeal (x + y) f := by
  ext μ
  rw [coeffEqFactorial_3, coeffEqFactorial_3, partialDerivFunIdentity, partialDerivFunIdentity]

theorem derivEqFderiv_2 (hf : f ∈ polynomialEqEval_2) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((differentiableAtGtAdd_2 hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem fderivEqPartialDerivFun (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • partialDerivFun 0 f + v 1 • partialDerivFun 1 f := funext fun z => by
  have hvImpl : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hvImpl]
  simp [partialDerivFun]

theorem fderivEqFilter (hf : f ∈ polynomialEqEval_2) (x v : Fin 2 → ℂ) :
    supportMemIdeal x (fun z => fderiv ℂ f z v) = filterInProof_3 v (supportMemIdeal x f) := by
  rw [fderivEqPartialDerivFun, symEqElim (polynomialEqEval_2.smul_mem (partialDerivFunMembership hf 0) _) (polynomialEqEval_2.smul_mem (partialDerivFunMembership hf 1) _),
    symMapSmulEq (partialDerivFunMembership hf 0), symMapSmulEq (partialDerivFunMembership hf 1), partialDerivFunEqPderiv_2 hf, partialDerivFunEqPderiv_2 hf, filterInProof_3,
    Fin.sum_univ_two]

theorem fderivGt_10 (hf : f ∈ polynomialEqEval_2) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ polynomialEqEval_2 := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (fderivMembership hf v)

theorem fderivGt_13 (hf : f ∈ polynomialEqEval_2) (x v : Fin 2 → ℂ) (k : ℕ) :
    (filterInProof_3 v)^[k] (supportMemIdeal x f) = supportMemIdeal x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← fderivEqFilter hf, ih (fderivMembership hf v),
      Function.iterate_succ_apply]

theorem fderivGt_6 (hf : f ∈ polynomialEqEval_2) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', derivEqFderiv_2 hf, ih (fderivMembership hf v), Function.iterate_succ_apply]

theorem iteratedDerivEqConstantCoeff_2 (hf : f ∈ polynomialEqEval_2) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((filterInProof_3 v)^[k] (supportMemIdeal x f)) := by
  rw [fderivGt_6 hf, fderivGt_13 hf, constantCoeffIdentity_7]
  simp only [zero_smul, add_zero]

theorem fEqZero_31 (hf : f ∈ polynomialEqEval_2) (x : Fin 2 → ℂ) (h : supportMemIdeal x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [iteratedDerivEqConstantCoeff_2 hf, h, Function.iterate_fixed (by simp [filterInProof_3]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (differentiableAtGtAdd_2 hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end SubringInjectiveCondition

open SubringInjectiveCondition in
theorem injectiveIffMapEqZeroSubtype : SubringInjectiveCondition := fun x =>
  ⟨⟨toFunEquiv x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (fEqZero_31 f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨partialDerivFunMembership hf i, partialDerivFunEqPderiv_2 hf x i⟩, addIdentity_944 _ x,
      iteratedDerivEqConstantCoeff_2 hf x⟩⟩

end Corollaries.EllipticTranscendence
