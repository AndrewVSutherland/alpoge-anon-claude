module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModLeDist (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hXZ : Indep X Z) (infinitePlaceInProof : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (univSup_2 (w.linearIndependentMemSubmodule β) (infinitePlaceInProof c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal E ∧ Indep E Z ∧
      eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      eventProbability (fun o => E o + w.fractionRingAlgebraMap P n (infinitePlaceInProof (Z o)) ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, distInProof_12⟩ := PairMemDomUpperData.zModLePow w hP (n := n) (β := β) hX
  obtain ⟨E, squarefreeInProof_10, hEi, hValuePos_60⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := fun o => w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o)) hXZ
    (fun ω ω' h => by simp only [PairMemDomUpperData.submoduleInProof_5, h]) distInProof_12.1
  have hEZ : Indep E Z := AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 (Y := E) hEi (fun ω ω' h => congrArg Prod.fst h)
  have hE : eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans hValuePos_60 distInProof_12.2
  refine ⟨E, squarefreeInProof_10, hEZ, hE, ?_⟩
  obtain ⟨finiteIndexInProof_14⟩ : Nonempty MixedSampleSpace := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.cardPos
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z finiteIndexInProof_14))
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule β) ((infinitePlaceInProof ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have hdB : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := addLeCard_2 (w.linearIndependentMemSubmodule β) hX (t := infinitePlaceInProof ∘ Z)
    (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := infinitePlaceInProof ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right hdB (Nat.cast_nonneg q))
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o))
    (C := fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (X o) ((infinitePlaceInProof ∘ Z) o)) ≠ lieLeNorm (w.linearIndependentMemSubmodule β) (X o) + (infinitePlaceInProof ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [PairMemDomUpperData.submoduleInProof_5, PairMemDomUpperData.submoduleSubfieldZMod, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.spanIdentity_12 hP, map_add]

theorem zModLeSubmodule (w : PairMemDomUpperData L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : MixedSampleSpace → expIdentity w.D q} {Y' : MixedSampleSpace → expIdentity w.D q'} (hXY : IsUniformLocal (pairVariables X Y')) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E hEInProof_18 : MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (pairVariables E hEInProof_18) ∧
      eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      eventProbability (fun o => hEInProof_18 o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      eventProbability (fun o => E o + hEInProof_18 o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  obtain ⟨F₀, hF₀⟩ := PairMemDomUpperData.zModLePow w hP (n := n) (β := β) hY
  obtain ⟨hEInProof_18, hIndepIff_2, hSubmodule_11, hSubmodule_12⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := fun o => w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y' o))
    hIndepIff.symm (fun ω ω' h => by simp only [PairMemDomUpperData.submoduleInProof_5, h]) hF₀.1
  obtain ⟨E₀, distInProof_12⟩ := PairMemDomUpperData.zModLePow w hP (n := n) (β := β) hX
  obtain ⟨E, squarefreeInProof_10, hEi, hValuePos_60⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod (V := fun o => w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o))
    hSubmodule_11.symm (fun ω ω' h => by simp only [PairMemDomUpperData.submoduleInProof_5, h]) distInProof_12.1
  have hind : Indep E hEInProof_18 :=
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := hEInProof_18) (AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 (Y := E) hEi (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans hValuePos_60 distInProof_12.2
  have hSubmoduleDistinct : eventProbability (fun o => hEInProof_18 o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans hSubmodule_12 hF₀.2
  refine ⟨E, hEInProof_18, indepIff.2 ⟨squarefreeInProof_10, hIndepIff_2, hind⟩, hE, hSubmoduleDistinct, ?_⟩
  have hw := addLeCard_2 (w.linearIndependentMemSubmodule β) hX (t := w.submoduleInProof_5 β Y')
    (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := w.submoduleInProof_5 β Y') hIndepIff (fun ω ω' h => by simp only [PairMemDomUpperData.submoduleInProof_5, h]))
    (B := q') (fun o => w.qBound_4 β (Y' o))
  have h2 : eventProbability (fun o => hEInProof_18 o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y' o) ∨
      lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (X o) (w.submoduleInProof_5 β Y' o)) ≠ lieLeNorm (w.linearIndependentMemSubmodule β) (X o) + w.submoduleInProof_5 β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun o h1 h2 h => h.elim h1 h2)) (add_le_add hSubmoduleDistinct hw)
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β X o))
    (C := fun o => hEInProof_18 o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y' o) ∨
      lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (X o) (w.submoduleInProof_5 β Y' o)) ≠ lieLeNorm (w.linearIndependentMemSubmodule β) (X o) + w.submoduleInProof_5 β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [PairMemDomUpperData.submoduleInProof_5, PairMemDomUpperData.submoduleSubfieldZMod] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.spanIdentity_12 hP, map_add]
  · linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
