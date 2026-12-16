module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries3

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.PowLePowIffLeftCardCongrTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsNeZero (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      BoxTileEstimates.PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (ζ : ∀ α, NeZeroFamZModCellData w sc (N α) (st α)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      CondSuccCondition (e.famBox_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := BoxTileEstimates.neZeroLeMul hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl rInProof_4 _ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J ζ _ v Hn J₀ ϖ hvImpl hvH hHn hJ₀ hMatrixBound hϖ hValueNeZero_16
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg hvImpl]
  have hInrGt_2 := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hsetImpl J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := hMatrixBound π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right hvH (by linarith)
      linarith)
  have valuationAlgebraMap_7 : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq hValueNeZero_16]
  rw [valuationAlgebraMap_7] at hInrGt_2
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card rInProof_4) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := hInrGt_2 X hX
  have primeInProof_33 : ArithmeticProofFramework.ResidueGeometry.H (fun o => e.boxInProof_7 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    InjectiveElimCondition.cardBound_126 e hvImpl hvH (by linarith) X hX hMatrixBound
  have hloc : Loc (fun o => e.boxInProof_7 v (X o)) := hX.1.comp fun x => e.boxInProof_7 v x
  have sqrtLog_7 : radius (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [radius_sq_entropyFiltration_eq_entropy hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact primeInProof_33.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have hLamEqAbsLeOfSqLeSq : radius (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 sqrtLog_7
  have hlab : dist ((e.famBox_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X)
      ((BoxTileEstimates.famBox e (fun α => (ζ α).toFamImpl) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((BoxTileEstimates.famBox e (fun α => (ζ α).toFamImpl) v).Y X ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o)) _ ≤ _
    rw [dist_comm, ArithmeticProofFramework.RadialMetricAction.distIdentity_4, ArithmeticProofFramework.RadialMetricAction.valuationIdentity_3, NNReal.coe_one, one_mul]
    exact hLamEqAbsLeOfSqLeSq
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have powLePowIffRightOfLtOne : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.famBox_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X)
        ((BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) v N).Y X)
      ≤ dist ((e.famBox_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X)
          ((BoxTileEstimates.famBox e (fun α => (ζ α).toFamImpl) v).Y X) +
        dist ((BoxTileEstimates.famBox e (fun α => (ζ α).toFamImpl) v).Y X)
          ((BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((BoxTileEstimates.famBox e _ v).Y X)]
        exact add_le_add hlab hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg hValueNeZero_16 hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end ArtinLSeries.BoxShearEstimates.PowLePowIffLeftCardCongrTheory
