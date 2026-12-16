module
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsScExp
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

namespace SumSmulSumUnivSuccTheory

theorem measurableCondition_4 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : MeasurableCondition m a) (hmn : m ≤ n) : MeasurableCondition n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end SumSmulSumUnivSuccTheory

theorem neZeroIdentity (hS : NeZeroMeasurableConditionCondition) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : UltrafilterTendstoAtTopRepData) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.AtTopMeasureCondition sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ ParWidthFactorialBoundTestData c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      ArtinLSeriesCondition_2 e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := ArtinLSeries.MatrixDimDimData.ScNotNonemptyIffEqEmptyTheory.existsScExp hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ logInProof_149 hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, hTT, -, hee, liftInProof_38, hτ, invLeInv, -, -, sinInProof_4⟩ := hci w sc g (ParWidthFactorialBoundTestData.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hCoefficientNormEqMulPos : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have hAevalGtElim : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast hAevalGtElim α
  have hQ1Impl : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast hAevalGtElim α
  have hleInProof : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (hQPos α)]
    exact Real.exp_le_exp.mpr (hsetImpl.hLogBound_3 α)
  have isPreconnectedInProof_12 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := hsetImpl.hLe_4 α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have hLogEqBy_2 : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (hQ1Impl α) (Nat.cast_nonneg _)
  have hExpIdentity_18 : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have he2Impl : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.tEqLeSelfPowLe
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (hleInProof α) (hQPos α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have hNeInProof : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos hCoefficientNormEqMulPos (hAevalGtElim α)).ne'⟩
  have hF : ∀ α, Nonempty (w.AtTopMeasureCondition sc' (K * Q α) (st α)) := fun α =>
    sinInProof_4 (st α) (K * Q α) (SumSmulSumUnivSuccTheory.measurableCondition_4 (hsetImpl.of_applyInProof α) hsetImpl.depth) (hsetImpl.tiles α) (hsetImpl.le_one α)
      (hLogEqBy_2 α) (hExpIdentity_18 α)
  refine ⟨sc', fun α => K * Q α, hNeInProof, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, liftInProof_38, hτ, invLeInv,
    ?_, ?_, ?_⟩
  · rw [hTT]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (isPreconnectedInProof_12 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (hQPos α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hCoefficientNormEqMulPos (hAevalGtElim α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (hExpIdentity_18 α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := hsetImpl.tilesInProof π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end ArtinLSeries.BoxTileEstimates
