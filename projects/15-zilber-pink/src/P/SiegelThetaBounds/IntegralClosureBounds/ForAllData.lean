import P.SiegelThetaBounds.IntegralClosureBounds.IsSaturated

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def PrimeOverCondition (𝔪 : Ideal (subringInProof_15 T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (mvPolynomialInProof_8 T) π O) ∧
  ∀ a : subringInProof_15 T, O.valuation a < 1 → a ∈ 𝔪
def IsOpenIsConnectedCondition (𝔪 : Ideal (subringInProof_15 T)) (f : L) : Prop := ∃ a : subringInProof_15 T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (submoduleMatrix_5 T) {f} ∧ a * f ∈ subringInProof_15 T
def subfieldInProof_2 (O : ValuationSubring L) (K : IntermediateField (submoduleMatrix_5 T) L) : Prop := ∀ ι : K →ₐ[submoduleMatrix_5 T] L,
  (∀ b : K, (b : L) ∈ subringInProof_15 T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def ForAllDataInProof (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def ForAllDataIdealCondition_3 : Prop := ForAllDataInProof fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (subringInProof_15 T)) f, 𝔪.IsPrime → (∀ O, PrimeOverCondition T 𝔪 O → f ∈ O) → IsOpenIsConnectedCondition T 𝔪 f
def SubmoduleAnalyticOnNhdCondition : Prop := ForAllDataInProof fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (submoduleMatrix_5 T) L) [FiniteDimensional (submoduleMatrix_5 T) K]
  (δ : Derivation ℤ L L), Prime π → Over (mvPolynomialInProof_8 T) π O → subfieldInProof_2 T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def ForAllDataIdealCondition_2 : Prop := ForAllDataInProof fun σ L _ _ _ T => ∀ (𝔪 : Ideal (subringInProof_15 T)) (K : IntermediateField (submoduleMatrix_5 T) L) [FiniteDimensional (submoduleMatrix_5 T) K]
  (ι ι' : K →ₐ[submoduleMatrix_5 T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, PrimeOverCondition T 𝔪 O → subfieldInProof_2 T O ι.fieldRange ∧ subfieldInProof_2 T O ι'.fieldRange) → (η : L) ∈ subringInProof_15 T → Q.eval₂ (mvPolynomialInProof_8 T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : subringInProof_15 T) ∉ 𝔪 →
    ∃ (b : K) (c : subringInProof_15 T), (b : L) ∈ subringInProof_15 T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def ValueGroupValuationSubringCondition : Prop := ForAllDataInProof fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (mvPolynomialInProof_8 T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ subringInProof_15 T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ subringInProof_15 T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def ForAllDataIdealCondition : Prop := ForAllDataInProof fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (subringInProof_15 T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : subringInProof_15 T) ∉ 𝔪 → (∀ O, PrimeOverCondition T 𝔪 O → subfieldInProof_2 T O (IntermediateField.adjoin (submoduleMatrix_5 T) {φ})) → IsOpenIsConnectedCondition T 𝔪 φ →
  IsOpenIsConnectedCondition T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, IsOpenIsConnectedCondition T 𝔪 (φ / T i₀ ^ a) ∧ IsOpenIsConnectedCondition T 𝔪 (T i₀ ^ a / φ)
def CharZeroIsAlgClosedCondition_44 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (subringInProof_15 x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (subringInProof_15 x)) (𝒯 : Finset (Fin n → subringInProof_15 x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ subringInProof_15 fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : subringInProof_15 x →+* W) (ϖ : W) (a : subringInProof_15 x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : subringInProof_15 T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : subringInProof_15 x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, IsOpenIsConnectedCondition T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ IsOpenIsConnectedCondition T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, PrimeOverCondition T 𝔪 O → subfieldInProof_2 T O (IntermediateField.adjoin (submoduleMatrix_5 T) {j φ})

def TotalDegreeCondition (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def matrixNeZero {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def CardCondition_2 : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, TotalDegreeCondition k (matrixNeZero φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), TotalDegreeCondition k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → TotalDegreeCondition k (matrixNeZero ψ M) (2 ^ (M + H + 2) ^ c)
def SubringExtCastGtCondition : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, TotalDegreeCondition k (matrixNeZero φ M) (2 ^ (M + 2) ^ c)
end PureShimura.N
