module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.TransvectionCones.AppIncGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def zMod_26 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem submoduleConditionSubmoduleZMod {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → MixedSampleSpace → ZMod m} {V V' : σ → MixedSampleSpace → ℤ} (hE : SubmoduleCondition_2 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (hAddDistinct_10 : eventProbability (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (inlInProof_57 : 0 ≤ τ) : SubmoduleCondition_2 τ' (submoduleZMod_3 E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have isSymmInProof_32 : 0 ≤ τ₀ := le_trans (ExportDependsOnTheory.valueNonneg_6 _) hAddDistinct_10
  refine ⟨?_, fun α => ?_⟩
  · have h := ExportDependsOnTheory.submoduleIndep hU (zMod_26 i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [submoduleZMod_3, zMod_26]
    · simp [submoduleZMod_3, zMod_26, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | submoduleZMod_3 E α j (u : ZMod m) α ω ≠ submoduleInProof_2 m (V' α) ω} ⊆
          ({ω | E α ω ≠ submoduleInProof_2 m (V α) ω} ∪ {ω | E j ω ≠ submoduleInProof_2 m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [submoduleZMod_3, Function.update_self, submoduleInProof_2] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc eventProbability (fun ω => submoduleZMod_3 E α j (u : ZMod m) α ω ≠ submoduleInProof_2 m (V' α) ω)
          ≤ productUniformMeasure.real (({ω | E α ω ≠ submoduleInProof_2 m (V α) ω} ∪ {ω | E j ω ≠ submoduleInProof_2 m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ productUniformMeasure.real ({ω | E α ω ≠ submoduleInProof_2 m (V α) ω} ∪ {ω | E j ω ≠ submoduleInProof_2 m (V j) ω}) +
              productUniformMeasure.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (productUniformMeasure.real {ω | E α ω ≠ submoduleInProof_2 m (V α) ω} + productUniformMeasure.real {ω | E j ω ≠ submoduleInProof_2 m (V j) ω}) +
              productUniformMeasure.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact hAddDistinct_10
        _ ≤ τ' := by linarith
    · have h1 : submoduleZMod_3 E i j (u : ZMod m) α = E α := by
        simp [submoduleZMod_3, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem PairMemDomUpperData.coreIdentity_2 (w : PairMemDomUpperData) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P h) n a fun ω α => E α ω) := by
  simp only [PairMemDomUpperData.lNeCard, PairMemDomUpperData.coneImpl, dite_eq_left, h, Cone.lNeCard]
  rw [spanIdentity_10]

end ZeroFreeHalfPlane
