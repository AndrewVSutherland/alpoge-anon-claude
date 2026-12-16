module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem ioiIdentity_12 {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    rangeIoi_2 n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold rangeIoi_2
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem icoIndicatorIoiIdentityEq (g : TendstoFinsetSumCondition) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rangeIoi_2 n (icoIndicatorLog g iA Q) = rangeIoi_2 1 (icoIndicatorLog g iA Q) := by
  have ha : ∀ m, m ≠ 0 → icoIndicatorLog g iA Q m = 0 := fun m hm => by
    funext μ
    simp [icoIndicatorLog, TendstoFinsetSumCondition.icoIndicator, hm]
  rw [ioiIdentity_12 ha hn, ioiIdentity_12 ha le_rfl]

private theorem indepInProof_28 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := h.pairwiseGtDisjoint
  have h' := (indepInProof (hDepPos_3 j) (hDepPos_3 k) (hd hjk)).locInProof g⁻¹
  have e : ∀ {Θ : Type} (Y : MixedSampleSpace → Θ), moveVar g⁻¹ (moveVar g Y) = Y := fun Y => by
    simpa using ExportDependsOnTheory.zIdentity_4 g⁻¹ Y
  rwa [e, e] at h'

theorem powLeMatrix_15 {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IntegralIdentityLogCondition N) (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (hL : IsUniformLocal (fun o α => Ls α o)) (α : κ) :
    rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - (sc.T ^ 5)⁻¹ ≤ conePairing (K.U.rationalPointEqOne N hN Ls) (entropyFiltration w.W (Ls α)) := by
  classical
  haveI : w.W.IsDense := Ext.isDense _
  obtain ⟨Λ, hptImpl, -⟩ := K.good κ N id Function.injective_id hN
  have hpt' : K.U.rationalPointEqOne N hN Ls = Λ.mvPolynomialEqAeval Ls := (hptImpl Ls hL).symm
  have hU := iffCardSubmoduleIndep.1 hL
  have hsum : ∑ γ, conePairing (entropyFiltration w.W (Ls α)) (Λ.part γ (Ls γ)) ≤ conePairing (K.U.rationalPointEqOne N hN Ls) (entropyFiltration w.W (Ls α)) := by
    rw [hpt', matrixIdentity]
    exact ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ _ _
  have hzeroImpl : ∀ γ, γ ≠ α → conePairing (entropyFiltration w.W (Ls α)) (Λ.part γ (Ls γ)) = 0 := by
    intro γ hγ
    rw [matrixIdentity]
    exact (matrixIdentity_19 (indepInProof_28 hU.2 hγ) (Λ.fix γ (Ls γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => hzeroImpl γ h) (by simp)] at hsum
  have hα := Λ.hMatrixLeO α (Ls α) (hU.1 α)
  have he : Function.extend id (fun β => icoIndicatorLog g (K.iA β) (quantitativeInProof_2 p)) 0 α = icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos id σ fun β => icoIndicatorLog g (K.iA β) (quantitativeInProof_2 p)) α =
      rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) := by
    unfold PairMemDomUpperData.rangeIoi_11
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [PairMemDomUpperData.extendPos, hτ, rangeIoi_2]) (by simp)]
    simp only [PairMemDomUpperData.extendPos, if_pos rfl]
    rw [he]
    exact icoIndicatorIoiIdentityEq g (K.iA α) (quantitativeInProof_2 p) sc.nBound
  rw [hm, matrixIdentity] at hα
  linarith [(abs_le.1 hα).1]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
