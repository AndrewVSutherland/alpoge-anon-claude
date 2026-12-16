module
public import P.GaloisPrimeEstimates.ProfileRealization.DivLtIffLtMulValNatCast
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem expIdentityLePow (w : PairMemDomUpperData L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → MixedSampleSpace → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → expIdentity w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (dec α (e, θ))) = e) ∧
        IsUniformLocal (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, eventProbability (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := CoprimePowRightIffSplitTheory.existsIsUnit (w.linearIndependentMemSubmodule β) (P : ℕ) n (w.primesZMod P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := CoprimePowRightIffSplitTheory.fEqCoeff (σ := σ)
    (fun c => w.primesZMod P hP n (w.linearIndependentMemSubmodule β c)) j hj.unit hX hZImpl hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => CoprimePowRightIffSplitTheory.zMod_89 (q := q α) (fun c => w.primesZMod P hP n (w.linearIndependentMemSubmodule β c)) j hj.unit,
    fun α => CoprimePowRightIffSplitTheory.injectiveZMod_3 _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [CoprimePowRightIffSplitTheory.zModIdentity_67 w hP n]
    exact CoprimePowRightIffSplitTheory.zModIdentity_60 _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem lamMatrix (w : PairMemDomUpperData L) {β : L ≃ₐ[ℚ] L} {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) (hω : w.subalgebraInProof ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.MatrixPosCardBitsData ω S n q) {X : (α : σ) → MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) :
    w.lamInProof ω S n a fun α => w.submoduleInProof_5 β (X α) := by
  obtain ⟨hA, hcard, differentiableOnEqExp⟩ := hst
  obtain ⟨idealInProof_10, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.rootSharpMordellConjecture (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [PairMemDomUpperData.submoduleInProof_5, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, differentiableOnEqExp P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hmqImpl : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have hSumMemRange := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, fractionRingMvPolynomial_13, frameFrame, iN, E, Q, dec, -, hred, hGt_9, -, hpr⟩ := expIdentityLePow w (β := β) hX
    (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indepInProof hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) hmqImpl
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : IsUniformLocal (pairVariables (fun o α => E α o) (fun o α => Q α o)) := ExportDependsOnTheory.submoduleIndep hGt_9 e
  refine ⟨E, ExportDependsOnTheory.submoduleSubmoduleHA hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X α o))
    rw [heq, hred]
  have hq0Impl : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have elimSym_2 := (hq α).2 P hP
  calc eventProbability (fun o => E α o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (X α) o))
      ≤ eventProbability (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ rankLeMinpoly S := by
      rw [div_le_iff₀ hq0Impl, rankLeMinpoly, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have hSumMemRange := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
