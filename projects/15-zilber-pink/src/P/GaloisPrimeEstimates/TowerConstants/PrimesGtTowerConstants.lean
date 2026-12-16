module
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtTowerConstants2
public import P.GaloisPrimeEstimates.TowerConstants.PowBound2
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.RangeLePow
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableGtIccLog
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.ProfileRealization.SumGt
public import P.GaloisPrimeEstimates.ProfileRealization.HXSubmoduleIndep
public import P.GaloisPrimeEstimates.ProfileRealization.InlMemInr
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtIccLog
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtPow
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace MGeRevPermApplyTheory
open ZeroFreeHalfPlane.DepTauCardDepData

section ConeClosedBallCondition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem powBoundInProof_264 (isLtInProof_6 : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  ZeroFreeHalfPlane.MGeRevPermApplyTheory.powBoundInProof_264 isLtInProof_6.1

theorem powLeG_2 (isLtInProof_6 : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  ZeroFreeHalfPlane.MGeRevPermApplyTheory.powLeG_2 isLtInProof_6.1

theorem primesInProof_11 (isLtInProof_6 : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, MeasurableCondition (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    MeasurableConditionCardCondition ω S (2 * m) a :=
  ZeroFreeHalfPlane.MGeRevPermApplyTheory.primesInProof_11 isLtInProof_6.1 hc hst hle

theorem primesGtIccLog (isLtInProof_6 : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA) (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : LogCondition κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (matrixEqCard (2 ^ h) (hEquiv x).2 (iccLog m k wd (r (hEquiv x).1) μ i / logInProof_9 (mGe m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hWLeD, hASImpl⟩ := powBoundInProof_264 isLtInProof_6
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hWLeD
  have hValueNonneg_25 : 0 ≤ 200 * ℓ := by linarith [isLtInProof_6.1.hLe_8]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hHt := powLeG_2 isLtInProof_6
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ hHt
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have hRangeEqInfinitePlace : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumEqCard : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [hRangeEqInfinitePlace]; refine le_trans (le_of_eq ?_) hHt; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have coreInProof_95 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m)) ≤ 1 := by
      unfold matrixEqCard; exact min_le_left _ _
    simpa using this
  have hPowEqHcast : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact hASImpl
  have hprodImpl := PairMemDomUpperData.SrcCompatAevalIffTgtData.inlMemInr (w := w) isLtInProof_6.powBoundAlgebraMap (n := 2 * m) (A := 2 ^ h) hPowEqHcast (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableConditionGtIccLog hT α a) coreInProof_95
    (isLtInProof_6.powLeQ hq isLtInProof_6.cardLeOne _).1 H
  have hst : MeasurableConditionCardCondition ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (matrixEqCard (2 ^ h) x.1 (iccLog m k wd (r x.2) μ i / logInProof_9 (mGe m))).toNNReal) := by
    refine primesInProof_11 isLtInProof_6 ?_ (fun _ _ x => ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableConditionGtIccLog hT x.2 x.1)
      (fun P x => coreInProof_95 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hreImpl := PiCongrLeftSymmApplyPiCongrLeftTheory.hXSubmoduleIndep (w := w) ((Equiv.prodComm _ _).trans hEquiv.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (matrixEqCard (2 ^ h) (hEquiv x).2 (iccLog m k wd (r (hEquiv x).1) μ i / logInProof_9 (mGe m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) hprodImpl
  refine PiCongrLeftSymmApplyPiCongrLeftTheory.monoInProof hreImpl ?_ ?_
  · rw [hRangeEqInfinitePlace]
  · rw [hSumEqCard]

theorem primesGtTowerConstants (isLtInProof_6 : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA) (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : LogCondition κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hWLeD, hASImpl⟩ := powBoundInProof_264 isLtInProof_6
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hWLeD
  have hLogEqLeTrans : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [isLtInProof_6.1.hLe_8])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hHt := powLeG_2 isLtInProof_6
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr hEquiv, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumEqCard : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ hHt
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ hASImpl
  have hsg := PairMemDomUpperData.SrcCompatAevalIffTgtData.sumGt_4 (w := w) isLtInProof_6.powBoundAlgebraMap (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableConditionTowerConstants hT (hEquiv x).1 (hEquiv x).2)
    (fun x _ d μ => by exact_mod_cast ZeroFreeHalfPlane.MGeRevPermApplyTheory.oneBound_54 _ Lp d μ)
    (isLtInProof_6.powLeQ hq isLtInProof_6.cardLeOne σ).1 H
  refine PiCongrLeftSymmApplyPiCongrLeftTheory.monoInProof hsg ?_ ?_
  · rw [hsum]
  · rw [hSumEqCard]

end ConeClosedBallCondition

end MGeRevPermApplyTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
