module

public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.MulBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem matrixEqOfApply_2 (P : MatrixInProof) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    MatrixInProof.of_applyInProof (fun j k => f (P j k)) h η = fun j μ => f (P.of_applyInProof h η j μ) := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs <;> simp [hf]

theorem matrixGt_15 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : MatrixInProof.SubringLamCondition (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k hNeInProof => h4 j k ?_⟩
  intro h0
  apply hNeInProof
  simp [h0, hf]

theorem matrixLog_6 (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (matrixInProof_139 r η k₀ i).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [matrixInProof_139]
    split_ifs with hk1Impl hk2Impl hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [matrixInProof_139]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [matrixInProof_139]
    have : r - (i + j) = 0 := by omega
    split_ifs with hk1Impl hk2Impl hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k hNeInProof
    by_contra hk
    apply hNeInProof
    simp only [matrixInProof_139]
    rw [if_neg (by omega), if_neg (by omega)]

def artinLSeries_53 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : NeZeroFamZModCellData w sc q F) : NeZeroFamZModCellData w sc q G :=
  e ▸ ζ

theorem artinLSeriesIdentity_3 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : NeZeroFamZModCellData w sc q F) : (artinLSeries_53 e ζ).toFamImpl = ζ.toFamImpl := by
  subst e
  rfl

theorem artinLSeries_58 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : NeZeroFamZModCellData w sc q F} (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) : ResidueFamilyEstimates.NeZeroSubmoduleZModData (artinLSeries_53 e ζ) := by
  subst e
  exact hζ

theorem famGtCard_2 {w : PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, FamImpl w (Γ α)} {e : σ → ℝ} (h : ∀ α, CondSuccCondition (FamImpl.smul c (F α)) (G α) (e α)) :
    CondSuccCondition (FamImpl.smul c (FamImpl.productSubmodules F)) (FamImpl.productSubmodules G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := CondSuccCondition.productSubmodules h X hX
  change dist (FamImpl.spanUniv_5 (fun α => FamImpl.smul c (F α)) X) (FamImpl.spanUniv_5 G X) ≤ _ at h2
  change dist (c • FamImpl.spanUniv_5 F X) (FamImpl.spanUniv_5 G X) ≤ _
  unfold FamImpl.spanUniv_5 at h2 ⊢
  rw [ArtinLSeries.ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory.spanIdentity_3]
  exact h2

theorem sqrtIdentity_3 {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem famIdentity_10 {w : PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) :
    (FamilyOperations.add (FamImpl.filterLocal 0) y).Y X = y.Y X := by
  simp [FamilyOperations.add, FamImpl.famInProof_4, FamImpl.filterLocal]

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory
