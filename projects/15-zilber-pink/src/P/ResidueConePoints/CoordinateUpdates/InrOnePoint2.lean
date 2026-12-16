module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.CoordinateUpdates.OnePointLeInsert
public import P.ResidueConePoints.CoordinateUpdates.CardLeToNNReal
public import P.ResidueConePoints.CoordinateUpdates.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem coneMatrixCondition_2 {n : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) : Cone.MatrixCondition_2 E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two]
  · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two]
  · simp [onePointZMod]

open Classical in
theorem inrOnePoint (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod M) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (hV : V none = lieLeNorm X)
    (locInl : ∀ a, Loc (V (some (.inl a))) ∧ IsDeterminedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsDeterminedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : SubmoduleCondition_2 τ E V) :
    let x := coneSubmoduleZMod S n b E none (some (.inr j))
    ∀ r, radius (fibZMod p N (onePoint_5 x) r) ^ 2 + 2 * N.card * (hi * coneInProof_15 p n (fun b' : σ₁ => b (some (.inr b'))) +
        rangeInProof_6 p n (b none) (b (some (.inr j)))) - matrixCard_3 matrixInProof_20 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      radius (fibZMod p (insert OnePoint.infty N) (Function.update (onePoint_5 x) OnePoint.infty (hi.toNNReal • entropyFiltration W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, hEImpl, hZImpl, hA, h1, h2⟩ := ECoeToNNRealTheory.indepLeCone_2 S j b N hW hT hn hcard hb hMatrixBound_2 hsupp hOnePointNotMemN hk hlo hlh hhi hτ hCardLeG
    X T₀ T₁ hNormLeT hM cardInProof_129 cardInProof_131 V hV locInl hV₁ E hE
  have hnum := ECoeToNNRealTheory.cardLeToNNReal (T := T) (matrixInProof_20 := matrixInProof_20) (lo := lo) (hi := hi) j b N hW hT hn hb hMatrixBound_2 hsupp hint hk hMatrixBound
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ windowRange p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ windowRange p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (hMatrixBound m μ h0).2
  have hex := onePointLeInsert S none (some (.inr j)) b N hW (by simp) hb hint' hd hOnePointNotMemN hk E' hEImpl hOnePointNotMemN
    (coneMatrixCondition_2 (E' none) (E' (some (.inr j)))) hZImpl
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', h1Impl, h2', h3Impl⟩ := hA b' hb'
      exact ⟨Δ', Z', h1Impl, h3Impl, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.eNNRealLeMetric p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.eNNRealLeMetric p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [ECoeToNNRealTheory.coneIdentity_13] at hex ⊢
  rw [ECoeToNNRealTheory.coneIdentity_13] at hex ⊢
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith
  have hφ : 0 ≤ binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have hT2Impl : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB2 : 0 ≤ matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have hMulLeT_2 : matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 := by gcongr
      _ = matrixInProof_20 ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [matrixCard_3]
  linarith

end ZeroFreeHalfPlane
