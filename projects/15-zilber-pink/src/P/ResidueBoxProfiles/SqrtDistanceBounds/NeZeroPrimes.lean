module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LocEqExpIdentity
public import P.ResidueBoxProfiles.SqrtDistanceBounds.CastAddEqV

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PrimesRightInvTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem primesZModIdentity {w : PairMemDomUpperData L} {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) (a : 𝓞 L) :
    w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := by
  unfold PairMemDomUpperData.fractionRingAlgebraMap
  rw [dif_pos hP]
  rfl

theorem finMean_2 {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rEqZero, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem existsSubmoduleZMod_3 (w : PairMemDomUpperData L) (q₁ qYImpl : ℕ) [NeZero q₁] [NeZero qYImpl] :
    ∃ (X : MixedSampleSpace → expIdentity w.D q₁) (Y : MixedSampleSpace → expIdentity w.D qYImpl), IsUniformLocal (pairVariables X Y) ∧ Loc (pairVariables X Y) := by
  exact existsSubmoduleExpIdentity (D := w.D) q₁ qYImpl

theorem zModInfty {w : PairMemDomUpperData L} {β : L ≃ₐ[ℚ] L} {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → expIdentity w.D q₁}
    {Y : MixedSampleSpace → expIdentity w.D qYImpl} (h : IsUniformLocal (pairVariables X Y)) (k : ℤ) :
    IsUniformLocal (w.submoduleSubfieldZMod β X fun o => (k : 𝓞 L) * w.submoduleInProof_5 β Y o) := by
  exact expIdentityGt (w.linearIndependentMemSubmodule β) h (k : 𝓞 L)

theorem locGtMul {w : PairMemDomUpperData L} {β : L ≃ₐ[ℚ] L} {q₁ qYImpl : ℕ} {X : MixedSampleSpace → expIdentity w.D q₁} {Y : MixedSampleSpace → expIdentity w.D qYImpl}
    (h : Loc (pairVariables X Y)) (k : ℤ) : Loc (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => (k : 𝓞 L) * w.submoduleInProof_5 β Y o)) := by
  exact locGtExpIdentity (w.linearIndependentMemSubmodule β) h (k : 𝓞 L)

theorem submoduleConditionGtZMod {w : PairMemDomUpperData L} {β : L ≃ₐ[ℚ] L} {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → expIdentity w.D q₁}
    {Y : MixedSampleSpace → expIdentity w.D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal (pairVariables E₆ E')) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) ω)) +
      eventProbability (fun ω => E' ω ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β Y ω)) + 12 * Fintype.card w.D * (qYImpl : ℝ) / q₁ ≤ τ)
    (v : ℕ) (hvImpl : v ≤ 6) :
    w.SubmoduleCondition_2 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => ((v : ℤ) : 𝓞 L) * w.submoduleInProof_5 β Y o)) := by
  have hrd := primesZModIdentity hP n
  have h := zModGt_32 (w.linearIndependentMemSubmodule β) hXY (w.primesZMod P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v hvImpl
  unfold PairMemDomUpperData.SubmoduleCondition_2
  simp only [hrd]
  exact h

theorem submoduleConditionGtMul {w : PairMemDomUpperData L} {β : L ≃ₐ[ℚ] L} {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → expIdentity w.D q₁}
    {Y : MixedSampleSpace → expIdentity w.D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.submoduleAddSubmonoid)
    {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal (pairVariables E₆ E'))
    (hind : Indep E' (pairVariables (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o)) E₆)) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ w.fractionRingAlgebraMap P 1 (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) ω)) +
      eventProbability (fun ω => E' ω ≠ w.fractionRingAlgebraMap P 1 (w.submoduleInProof_5 β Y ω)) + 12 * Fintype.card w.D * (qYImpl : ℝ) / q₁ ≤ τ) :
    w.SubmoduleCondition_2 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o))
          (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.submoduleInProof_5 β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pairVariables (fun o (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := primesZModIdentity hSp 1
  have h := elimGtExpIdentity (w.linearIndependentMemSubmodule β) hXY hP (w.primesZMod P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold PairMemDomUpperData.SubmoduleCondition_2
  simp only [hrd]
  exact h.1

theorem submoduleCondition_31 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : PairMemDomUpperData L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → MixedSampleSpace → 𝓞 L} {V' : σ' → MixedSampleSpace → 𝓞 L}
    (h : w.SubmoduleCondition_2 P n τ (Sum.elim E E') (Sum.elim V V')) : w.SubmoduleCondition_2 P n τ E V := by
  exact posGtInl (f := fun a => w.fractionRingAlgebraMap P n a) h

theorem lamInProof_22 {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V) : w.lamInProof ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end PrimesRightInvTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
