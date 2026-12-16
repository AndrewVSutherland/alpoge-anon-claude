module

public import P.GaloisPrimeEstimates.ScaleParameters.Quantitative
public import P.GaloisPrimeEstimates.ScaleParameters.CardLeMatrix
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry SubLeftInjLtOfLtOfEqTheory

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → DepTauCardDepData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem cardLeMatrix_6 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (Y' : ∀ α, MixedSampleSpace → ZMod (ST.D α * ST.h ^ 2)) (hY' : ∀ α, IsUniformLocal (Y' α))
    (W : MixedSampleSpace → ∀ α, ZMod (ST.h * ST.D α)) (B : FamElimInrDepNilData) (hB : B.Is W) :
    -(∑ α, s α * rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scInProof.e * sc.T ^ 2)) ≤
      conePairing (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Y') (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.hValuePos.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hk : Setoid.ker W = B.existsArithmeticAbelianHeights := hB
  have htop : B.top w.A.toGaussianGeometry = entropyFiltration w.A.toGaussianGeometry W := by
    rw [FamElimInrDepNilData.top, entropyFiltration, hk]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
  have hPdimT : (1 : ℝ) ≤ (P : ℝ) * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ (by linarith))
  have hfac : ∀ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * ((P : ℝ) * sc.T ^ 41) := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hPowBound_13 α
    exact (Real.log_le_log hpos hle).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α))
  have hBtop : radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ ST.scInProof.T ^ 2 := by
    rw [htop, radius_sq_entropyFiltration_eq_entropy hB.detLog, ST.hMulIdentity.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) := logBound_3 hB.detLog
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.cardLeMatrix_5 ST.MatrixSuccCondition hs' Y' hY' B hBtop
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * rangeIoi_2 ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) P (s α) 1) =
      ∑ α, s α * rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) P (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.hMulIdentity.2.1]
  have e4 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.scInProof.e * ST.scInProof.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.scInProof.e * sc.T ^ 2) := by
    rw [ST.hMulIdentity.2.2.2.2]; ring
  rw [hsum, e4] at key
  linarith

end ZeroFreeHalfPlane
