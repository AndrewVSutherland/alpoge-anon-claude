module
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.Split
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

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

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.reindexImpl {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β (fun α => q' (eqv α)) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : IsUniformLocal fun o α => X (eqv α) o := by
    have := ExportDependsOnTheory.submoduleIndep hX (Equiv.piCongrLeft (fun α => expIdentity w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindexImpl hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α₁ o)) = fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem qGt_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n Q : ℕ} (h : w.MatrixPosCardBitsData ω S n fun _ : Unit => Q)
    (ι : Type) : w.MatrixPosCardBitsData ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem qGt {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.MatrixPosCardBitsData ω S n fun _ : Unit => q₀)
    (h₁ : w.MatrixPosCardBitsData ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.MatrixPosCardBitsData ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem elimInProof_32 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.MatrixPosCardBitsData ω S n q) (h' : w.MatrixPosCardBitsData ω S n q') : w.MatrixPosCardBitsData ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end ZeroFreeHalfPlane.Field.QuantitativeImpl
