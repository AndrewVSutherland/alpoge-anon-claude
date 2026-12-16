import P.MilnorWoodMethod.BranchedCoverFunctions.SubmoduleLeAdd
import P.MilnorWoodMethod.BranchedCoverFunctions.MaxDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace NonnegOfMulNonnegLeftTopologicalTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem addInclusion (measureInProof_2 : TopologicalSpaceT2SpaceCondition) (hU : U.MvPolynomialEvalCondition) (φ : X → ℝ) : U.isBoundedAtImInftyGtModularForm φ ⊆ U.countableLeIntermediateField (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (measureInProof_2 n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have hC0Impl : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul hC0Impl]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem mvPolynomialMemAdd_2 (finsuppAntidiagIffDegree : TopologicalSpaceMvPolynomial) (finrankEqSubmodule : AddSubmonoidIsFormCondition_2) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.countableLeIntermediateField (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.isBoundedAtImInftyGtModularForm (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := mvPolynomialMemAdd finsuppAntidiagIffDegree hU hφ
  obtain ⟨e, c, qIdentity⟩ := finrankEqSubmodule n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (qIdentity (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem addLePow_251 (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end NonnegOfMulNonnegLeftTopologicalTheory

theorem measureMulIdentity : ArithmeticCondition_486 := by
  intro sh measureInProof_2 finsuppAntidiagIffDegree be finrankEqSubmodule mulIdentity_28 n X _ U hU
  have hα := NonnegOfMulNonnegLeftTopologicalTheory.submoduleLeAdd_7 sh measureInProof_2 be mulIdentity_28 hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := NonnegOfMulNonnegLeftTopologicalTheory.mvPolynomialMemAdd_2 finsuppAntidiagIffDegree finrankEqSubmodule hU hφ
  obtain ⟨a', b', hbdd⟩ := NonnegOfMulNonnegLeftTopologicalTheory.mvPolynomialMemAdd finsuppAntidiagIffDegree hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have hZeroLeOneIdentity := fun f (hf : f ∈ U.countableLeIntermediateField φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have hZeroLeOneIdentity_4 := fun f (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(NonnegOfMulNonnegLeftTopologicalTheory.submoduleLeDim (hΔ _) (fun f hf => hf.2.1) hZeroLeOneIdentity (hα _).1).1,
    (NonnegOfMulNonnegLeftTopologicalTheory.submoduleLeDim (hΔ _) (fun f hf => hf.2.1) hZeroLeOneIdentity_4 (hα _).1).1, ?_,
    NonnegOfMulNonnegLeftTopologicalTheory.addInclusion measureInProof_2 hU φ, U.asIdealEqP * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact NonnegOfMulNonnegLeftTopologicalTheory.maxDetIdentity hf.1 (hZeroLeOneIdentity f hf)
    · exact NonnegOfMulNonnegLeftTopologicalTheory.maxDetIdentity hf.1 (hZeroLeOneIdentity_4 f hf)
  · have h := (NonnegOfMulNonnegLeftTopologicalTheory.submoduleLeDim (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.countableLeIntermediateField (s • φ)) : ℝ) ≤ U.asIdealEqP * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.asIdealEqP * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (NonnegOfMulNonnegLeftTopologicalTheory.addLePow_251 b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end Arithmetic.MilnorWood.BranchedCoverAnalysis
