module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.PrimeFamilies.Split
public import P.GaloisPrimeEstimates.PrimeFamilies.FamilyConditionDrop
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PiCongrLeftSymmApplyPiCongrLeftTheory

def cardBound_2 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem qGt {σ τ τ' : Type} {ω : TotalDegreeRegularCondition} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : MatrixPosCardBitsData ω S n fun _ : τ => q) (h₂ : MatrixPosCardBitsData ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (hAevalGtElim : 0 < Q) :
    MatrixPosCardBitsData ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hAevalGtElim) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem monoInProof {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem piCongrLeftSymmApply {σ : Type} [Fintype σ] [DecidableEq σ] {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.FamilyCondition ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem hXSubmoduleIndep {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : PairMemDomUpperData}
    {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) (haaImpl : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a p B e) : w.SrcCompatAevalIffTgtData ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : IsUniformLocal fun o (α : σ) => X (eq α) o := by
    have := ExportDependsOnTheory.submoduleIndep hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').reindexImpl hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → lieLeNorm (X β₁) = lieLeNorm (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => lieLeNorm (X (eq α))) ∘ eq.symm) = fun β => lieLeNorm (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine piCongrLeftSymmApply h1 fun P hP => ?_
  funext β
  simp [haaImpl P hP]

end PiCongrLeftSymmApplyPiCongrLeftTheory

end ZeroFreeHalfPlane
