module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ProfileRealization.Split
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PiCongrLeftSymmApplyPiCongrLeftTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem piCongrLeftSymmApply {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.FamilyCondition ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem monoInProof {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem hXSubmoduleIndep {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : PairMemDomUpperData L}
    {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) (haaImpl : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β p B e) : w.SrcCompatAevalIffTgtData ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : IsUniformLocal fun o (α : σ) => X (eq α) o := by
    have := ExportDependsOnTheory.submoduleIndep hX (Equiv.piCongrLeft (fun β => expIdentity w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').reindexImpl hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X β₁ o)) = fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X (eq α) o)) ∘ eq.symm) = fun β' o => lieLeNorm (w.linearIndependentMemSubmodule β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine piCongrLeftSymmApply h1 fun P hP => ?_
  funext β'
  simp [haaImpl P hP]

end PiCongrLeftSymmApplyPiCongrLeftTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
