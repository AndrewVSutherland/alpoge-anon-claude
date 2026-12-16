module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence
open MvPowerSeries
open scoped ContDiff

namespace IsSymmSndFDerivAtOfOmegaFderivClmTheory

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem differentiableAtGtAdd_2 (hf : f ∈ polynomialEqEval_2) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem fderivMembership (hf : f ∈ polynomialEqEval_2) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ polynomialEqEval_2 := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem partialDerivFunMembership (hf : f ∈ polynomialEqEval_2) (i : Fin 2) : partialDerivFun i f ∈ polynomialEqEval_2 := fderivMembership hf _

theorem powMembership_15 (hf : f ∈ polynomialEqEval_2) (i : Fin 2) (n : ℕ) : (partialDerivFun i)^[n] f ∈ polynomialEqEval_2 := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (partialDerivFunMembership hf i)

theorem partialDerivFunIdentity_7 (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) (i : Fin 2) :
    partialDerivFun i (f + g) = partialDerivFun i f + partialDerivFun i g := funext fun z => by
  simp [partialDerivFun, fderiv_add (differentiableAtGtAdd_2 hf z) (differentiableAtGtAdd_2 hg z)]

theorem partialDerivFunIdentity_6 (hf : f ∈ polynomialEqEval_2) (c : ℂ) (i : Fin 2) : partialDerivFun i (c • f) = c • partialDerivFun i f :=
  funext fun z => by simp [partialDerivFun, fderiv_const_smul (differentiableAtGtAdd_2 hf z)]

theorem partialDerivFunIdentity_3 (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) (i : Fin 2) :
    partialDerivFun i (f * g) = partialDerivFun i f * g + f * partialDerivFun i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (differentiableAtGtAdd_2 hf z) (differentiableAtGtAdd_2 hg z)]
  simp [partialDerivFun]
  ring

theorem partialDerivFunEqZero (c : ℂ) (i : Fin 2) : partialDerivFun i (fun _ => c) = 0 := funext fun z => by
  simp [partialDerivFun]

theorem partialDerivFunIdentity_5 (hf : f ∈ polynomialEqEval_2) : partialDerivFun 0 (partialDerivFun 1 f) = partialDerivFun 1 (partialDerivFun 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem partialDerivFunIdentity_4 (hf : f ∈ polynomialEqEval_2) (n : ℕ) :
    (partialDerivFun 1)^[n] (partialDerivFun 0 f) = partialDerivFun 0 ((partialDerivFun 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← partialDerivFunIdentity_5 hf, ih (partialDerivFunMembership hf 1),
      Function.iterate_succ_apply]

theorem powEqAntidiagonal (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) (i : Fin 2) (n : ℕ) :
    (partialDerivFun i)^[n] (f + g) = (partialDerivFun i)^[n] f + (partialDerivFun i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partialDerivFunIdentity_7 hf hg,
      ih (partialDerivFunMembership hf i) (partialDerivFunMembership hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem partialDerivFunIdentity_2 (hf : f ∈ polynomialEqEval_2) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (partialDerivFun i)^[n] (c • f) = c • (partialDerivFun i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partialDerivFunIdentity_6 hf, ih (partialDerivFunMembership hf i),
      Function.iterate_succ_apply]

theorem partialDerivFunIdentity (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (partialDerivFun i)^[n] (fun z => f (z + y)) = fun z => (partialDerivFun i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [partialDerivFun, fderiv_comp_add_right]

end IsSymmSndFDerivAtOfOmegaFderivClmTheory

end Corollaries.EllipticTranscendence
