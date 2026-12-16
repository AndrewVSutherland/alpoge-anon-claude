module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
import P.ResidueConePoints.ProjectiveLinePoints.RangeIoiNonneg2
import P.ResidueConePoints.ProjectiveLinePoints.InrLeMatrix
import P.ResidueConePoints.ProjectiveLinePoints.RangeIoiLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

def matrixCard_2 (matrixInProof_20 T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  matrixCard_3 matrixInProof_20 T τ card k + 100 * k ^ 2 * (e₁ + 3) * matrixInProof_20 * T + 10 * matrixInProof_20 ^ 2 * T + 1

def matrixInProof_105 (matrixInProof_20 T : ℝ) : ℕ := ⌈matrixInProof_20 ^ 2 * T ^ 2⌉₊

theorem inrLeMatrix_2 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (hc : Function.Injective c) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ rangeIoi_9 n b ∧ √(rangeIoi_9 n b) ≤ matrixInProof_20 * T ∧ (∀ v, radius (D.z v) ≤ √(rangeIoi_9 n b) + e₁) ∧
    (k : ℝ) ^ 2 * rangeIoi_9 n b - 2 * k * rangeIoi_7 n (b none) (b (some (.inr j))) -
        matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ∧
    ∀ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.A.toGaussianGeometry) ^ 2 ≤ 3 * T → ∀ v,
      -(rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) + (rangeIoi_2 n (b none) +
        rangeIoi_3 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        conePairing (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  have h1 := SysCoreTheory_2.rangeIoiNonneg_2 w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4 hint hk hMatrixBound hlo hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, SysCoreTheory_2.rangeIoiLePow w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4 hint hk hMatrixBound hlo hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ,
    SysCoreTheory_2.inrLeMatrix w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4 hint hk hMatrixBound hlo hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ⟩

end ZeroFreeHalfPlane
