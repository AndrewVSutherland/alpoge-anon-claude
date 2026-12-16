module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence
open MvPowerSeries

namespace CorollariesCondition_484

theorem analyticOnNhdIff {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ polynomialEqEval_2 ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem addMembership_22 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ polynomialEqEval_2) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ polynomialEqEval_2 :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def fderivSingle_3 (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem analyticOnNhdFderivSingle {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (fderivSingle_3 i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem analyticOnNhdFderivSingle_2 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((fderivSingle_3 i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact analyticOnNhdFderivSingle ih i

theorem partialDerivFunEqFderivSingle_2 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : partialDerivFun i (fun ε => G (a, ε)) = fun ε => fderivSingle_3 i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold partialDerivFun fderivSingle_3
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem partialDerivFunEqFderivSingle {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (partialDerivFun i)^[n] (fun ε => G (a, ε)) = fun ε => (fderivSingle_3 i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, partialDerivFunEqFderivSingle_2 (analyticOnNhdFderivSingle_2 hG i n), Function.iterate_succ_apply']

def coeffInProof_35 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (supportMemIdeal 0 fun ε => U (a, ε))

theorem coeffMembership_18 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    coeffInProof_35 U μ ∈ polynomialEqEval_2 := by
  have e : coeffInProof_35 U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (fderivSingle_3 0)^[μ 0] ((fderivSingle_3 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (partialDerivFun 0)^[μ 0] ((partialDerivFun 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [partialDerivFunEqFderivSingle hU, partialDerivFunEqFderivSingle (analyticOnNhdFderivSingle_2 hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (analyticOnNhdFderivSingle_2 (analyticOnNhdFderivSingle_2 hU 1 _) 0 _ (a, 0) trivial) hp)

def subringInProof_469 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : subringInProof_51 (subringInProof_51 ℂ) := fun μ => supportMemIdeal 0 (coeffInProof_35 U μ)

theorem coeffIdentity_373 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (subringInProof_469 U) = supportMemIdeal 0 (coeffInProof_35 U μ) := rfl

theorem constantCoeffIdentity_7 (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (supportMemIdeal x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (partialDerivFun 0)^[(0 : Fin 2 →₀ ℕ) 0] ((partialDerivFun 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem isUnitSubring_3 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU0Impl : U 0 ≠ 0) : IsUnit (subringInProof_469 U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeffIdentity_373, isUnit_iff_constantCoeff,
    constantCoeffIdentity_7, coeffInProof_35, coeff_zero_eq_constantCoeff_apply, constantCoeffIdentity_7]
  rw [Prod.zero_eq_mk] at hU0Impl
  exact isUnit_iff_ne_zero.2 hU0Impl

section Laws
variable (L : SubringInjectiveCondition)
include L

theorem chartMatrixLe (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ polynomialEqEval_2) (hψ : ψ ∈ polynomialEqEval_2) :
    supportMemIdeal x (φ * ψ) = supportMemIdeal x φ * supportMemIdeal x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem sumIdentity_834 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ polynomialEqEval_2) : supportMemIdeal x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • supportMemIdeal x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : polynomialEqEval_2) : polynomialEqEval_2) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem sumIdentity_150 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ polynomialEqEval_2) :
    supportMemIdeal x (∑ i ∈ s, φ i) = ∑ i ∈ s, supportMemIdeal x (φ i) := by
  simpa using sumIdentity_834 L x s (fun _ => 1) hφ

theorem partialDerivFunEqPderiv (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ polynomialEqEval_2) :
    (partialDerivFun i)^[n] φ ∈ polynomialEqEval_2 ∧ supportMemIdeal x ((partialDerivFun i)^[n] φ) = (pderiv i)^[n] (supportMemIdeal x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem coeffIdentity_393 (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ polynomialEqEval_2) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (supportMemIdeal (x₀ + a) f)) ∈ polynomialEqEval_2 ∧
      supportMemIdeal 0 (fun a => coeff ν (supportMemIdeal (x₀ + a) f)) = coeff ν (shift (supportMemIdeal x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := partialDerivFunEqPderiv L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := partialDerivFunEqPderiv L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (supportMemIdeal (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (partialDerivFun 0)^[ν 0] ((partialDerivFun 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partialDerivFun 0)^[ν 0] ((partialDerivFun 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partialDerivFun 0)^[ν 0] ((partialDerivFun 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := addMembership_22 m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := sumIdentity_834 L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem addIdentity_656 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ polynomialEqEval_2) (y : Fin 2 → ℂ) :
    supportMemIdeal 0 (fun z => φ (z + y)) = supportMemIdeal y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem addEqSum_19 {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ polynomialEqEval_2) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ polynomialEqEval_2) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    supportMemIdeal (x₀ + a) f * supportMemIdeal 0 (fun ε => U (a, ε)) = ∑ i, g i a • supportMemIdeal x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ polynomialEqEval_2 := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (supportMemIdeal 0) (funext (hfg a))
  rw [e₁, e₂, chartMatrixLe L 0 (addMembership_22 hf _) m, sumIdentity_834 L 0 _ _ fun i => addMembership_22 (hh i) x,
    addIdentity_656 L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [addIdentity_656 L (hh i)]

end Laws

theorem subringMvPowerSeries_11 (L : SubringInjectiveCondition) : AnalyticOnNhdUnivCondition_5 := by
  intro κ _ f U g h x₀ x hf hU hU0Impl hgh hfg
  refine ⟨subringInProof_469 U, isUnitSubring_3 hU0Impl, MvPowerSeries.ext fun μ => ?_⟩
  have matrixInProof_8 := fun ν => (coeffIdentity_393 L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (supportMemIdeal (x₀ + a) f)) * coeffInProof_35 U p.2) =
      ∑ i, coeff μ (supportMemIdeal x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (addEqSum_19 L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, coeffInProof_35, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (supportMemIdeal x₀ f) * subringInProof_469 U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, supportMemIdeal 0 (fun a => coeff p.1 (supportMemIdeal (x₀ + a) f)) * supportMemIdeal 0 (coeffInProof_35 U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(coeffIdentity_393 L x₀ hf p.1).2, coeffIdentity_373]
    _ = supportMemIdeal 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (supportMemIdeal (x₀ + a) f)) * coeffInProof_35 U p.2) := by
        rw [sumIdentity_150 L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (supportMemIdeal (x₀ + a) f)) * coeffInProof_35 U p.2)
          fun p => Subalgebra.mul_mem _ (matrixInProof_8 p.1) (coeffMembership_18 hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (chartMatrixLe L 0 (matrixInProof_8 p.1) (coeffMembership_18 hU p.2)).symm
    _ = ∑ i, coeff μ (supportMemIdeal x (h i)) • supportMemIdeal 0 (g i) := by rw [key, sumIdentity_834 L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (supportMemIdeal 0 (g i)) * map C (supportMemIdeal x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end CorollariesCondition_484

theorem antidiagonalInProof : CorollariesCondition_484 := CorollariesCondition_484.subringMvPowerSeries_11

end Corollaries.EllipticTranscendence
