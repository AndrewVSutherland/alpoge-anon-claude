module
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem zModLeDist {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hXZ : Indep X Z) (infinitePlaceInProof : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(infinitePlaceInProof c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ (m : ℝ) / q ∧
      eventProbability (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod m) ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, distInProof_12⟩ := zModLePow (m := m) hX
  obtain ⟨E, squarefreeInProof_10, hEi, hValuePos_60⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := submoduleInProof_2 m (lieLeNorm X)) hXZ
    (fun ω ω' h => by simp only [submoduleInProof_2, lieLeNorm, h]) distInProof_12.valuationIdentity_2
  have hEZ : Indep E Z := AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 (Y := E) hEi (fun ω ω' h => congrArg Prod.fst h)
  have hE : eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ (m : ℝ) / q := le_trans hValuePos_60 distInProof_12.2
  refine ⟨E, squarefreeInProof_10, hEZ, hE, ?_⟩
  have hw := ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow hX (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := infinitePlaceInProof ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω)
    (C := fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ω ≠ lieLeNorm X ω + (infinitePlaceInProof ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [submoduleInProof_2] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem zModLeSubmodule {q q' : ℕ} [NeZero q] [NeZero q'] {X : MixedSampleSpace → ZMod q} {Y' : MixedSampleSpace → ZMod q'}
    (hXY : IsUniformLocal (pairVariables X Y')) (m : ℕ) [NeZero m] :
    ∃ E hEInProof_18 : MixedSampleSpace → ZMod m, IsUniformLocal (pairVariables E hEInProof_18) ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ (m : ℝ) / q ∧
      eventProbability (fun ω => hEInProof_18 ω ≠ submoduleInProof_2 m (lieLeNorm Y') ω) ≤ (m : ℝ) / q' ∧
      eventProbability (fun ω => E ω + hEInProof_18 ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  obtain ⟨F₀, hF₀⟩ := zModLePow (m := m) hY
  obtain ⟨hEInProof_18, hIndepIff_2, hSubmodule_11, hSubmodule_12⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := submoduleInProof_2 m (lieLeNorm Y')) hIndepIff.symm
    (fun ω ω' h => by simp only [submoduleInProof_2, lieLeNorm, h]) hF₀.valuationIdentity_2
  obtain ⟨E₀, distInProof_12⟩ := zModLePow (m := m) hX
  obtain ⟨E, squarefreeInProof_10, hEi, hValuePos_60⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := submoduleInProof_2 m (lieLeNorm X)) hSubmodule_11.symm
    (fun ω ω' h => by simp only [submoduleInProof_2, lieLeNorm, h]) distInProof_12.valuationIdentity_2
  have hind : Indep E hEInProof_18 :=
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := hEInProof_18) (AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 (Y := E) hEi (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ (m : ℝ) / q := le_trans hValuePos_60 distInProof_12.2
  have hSubmoduleDistinct : eventProbability (fun ω => hEInProof_18 ω ≠ submoduleInProof_2 m (lieLeNorm Y') ω) ≤ (m : ℝ) / q' := le_trans hSubmodule_12 hF₀.2
  refine ⟨E, hEInProof_18, indepIff.2 ⟨squarefreeInProof_10, hIndepIff_2, hind⟩, hE, hSubmoduleDistinct, ?_⟩
  have hw := ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow hX (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := lieLeNorm Y') hIndepIff (fun ω ω' h => by simp only [lieLeNorm, h]))
    (fun ω => by rw [abs_of_nonneg (ENNRealIsDenseTheory.neZeroSubmoduleLe Y' ω)]; exact ENNRealIsDenseTheory.qBound_3 Y' ω)
  have h2 : eventProbability (fun ω => hEInProof_18 ω ≠ submoduleInProof_2 m (lieLeNorm Y') ω ∨ lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ω ≠ lieLeNorm X ω + lieLeNorm Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add hSubmoduleDistinct hw)
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω)
    (C := fun ω => hEInProof_18 ω ≠ submoduleInProof_2 m (lieLeNorm Y') ω ∨ lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ω ≠ lieLeNorm X ω + lieLeNorm Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [submoduleInProof_2] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end ZeroFreeHalfPlane
