module
public import P.GaloisPrimeEstimates.TowerConstants.ExpCardGt
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PiCongrLeftMGeTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mGe_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n a β q' B e := by
  subst hq
  exact h

theorem hXEquivGt {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (hEquiv : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n s β (fun p => q (hEquiv.symm p)) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P x => s P (hEquiv x)) β q B e := by
  intro X hX
  have hX' : IsUniformLocal (fun o (p : Fin A × Fin A) => X (hEquiv.symm p) o) :=
    ZeroFreeHalfPlane.PiCongrLeftMGeTheory.propextEqSymmApplyGt hX (Equiv.piCongrLeft' (fun x => expIdentity w.D (q x)) hEquiv)
  have h2 := (h (fun p => X (hEquiv.symm p)) hX').reindexImpl hst hEquiv.symm
  have hV : ((fun p o => lieLeNorm (w.linearIndependentMemSubmodule β) (X (hEquiv.symm p) o)) ∘ hEquiv.symm.symm) =
      fun x o => lieLeNorm (w.linearIndependentMemSubmodule β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X y o)) = fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (hEquiv.symm_apply_apply x)
  have ha : (fun P => s P ∘ hEquiv.symm.symm) = fun P x => s P (hEquiv x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem cardGtNonneg {w : PairMemDomUpperData L} {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ ZeroFreeHalfPlane.PiCongrLeftMGeTheory.cardGt_3 g Lp m (m * wd) ∧
      ZeroFreeHalfPlane.PiCongrLeftMGeTheory.cardGt_3 g Lp m (m * wd) ≤ ZeroFreeHalfPlane.PiCongrLeftMGeTheory.cardGt_3 g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.expInProof_8 Lp / 2 * Real.exp (((ZeroFreeHalfPlane.PiCongrLeftMGeTheory.cardGt_3 g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact ZeroFreeHalfPlane.PiCongrLeftMGeTheory.cardGtNonneg hR.1

end PiCongrLeftMGeTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
