import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open matrixInProof_3 (DenEqvCondition Eqv DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero)

def mulIdentity {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def BijOnClosedCondition : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => T.EvalIsCompactCondition → m.DifferentiableExpCondition_2 V → ∀ 𝓗, mulIdentity m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ AlgebraicNumbersImpl →
  V.valuation (s.1 * p ^ T.k) = 1 → submoduleInProof_25 m m V s δ x → (∃ Φ φ, filterInProof p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def ZModPrimeCondition : Prop := ∀ (n p : ℕ) (κ B B' : FlipCondition n ℤ) (x : MatrixMvPolynomialCondition n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (FlipCondition n ℤ)), expSym (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → expSym (p ^ 2) (Bᵀ * κ * B') 0
def PrimeZModCondition_9 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : FlipCondition n (ZMod p)) (W : Submodule (ZMod p) (MatrixMvPolynomialCondition n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (MatrixMvPolynomialCondition n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure SubmoduleMatrixCondition (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (MatrixMvPolynomialCondition D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ integralBound 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : FlipCondition D.n ℤ
  a : Fin r → ℂ
  cenImpl : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (complexDimension D.L D.y₀) ↪ Fin r
  subgroupZMod_3 : Complex.I • comapIdentity D.y₀ = ∑ j, e (J j, 1)
def One (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := ContainsSpecialLinearImpl D D.y₀ 𝔱 ∧ ValuationPrimesFinrankCondition D.y₀ 𝔱 ⊤
def PolynomialSubringCondition : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (SubmoduleMatrixCondition D 𝔱)
def ValuationPrimesSubmoduleCondition : Prop := ∀ (D : Dt) M, 0 < M → 3 ∣ M → D.valuationPrimes ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (algebraMapIffMul '' (D.subMembership M : Set (memPts D.n)))
def SubmoduleMatrixCondition.H {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} (ρ : SubmoduleMatrixCondition D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (FlipCondition D.n ℚ) :=
  {β | DenEqvCondition D D p β ∧ Eqv p M β 1 ∧ Commute β (isAlgebraicIff ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank β : FlipCondition D.n ℂ) i j ∈ V) ∧ ∃ i j, idealEqFinrank β i j ∉ V}
def mulIdentityEqMatrix : Prop := ∀ D 𝔱 (ρ : SubmoduleMatrixCondition D 𝔱) M, 0 < M → 3 ∣ M → D.valuationPrimes ⊤ D.y₀ → PrimeValuationSubringCondition fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* FlipCondition D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.subMembership M, μ g = isAlgebraicIff γ.1) → (∀ γ ∈ D.subMembership M, isAlgebraicIff γ.1 ∈ Set.range μ) →
      mulIdentity Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → DenEqvCondition D D d η → η * η' = 1 → Commute η (isAlgebraicIff ρ.ω) →
    DimFinrankCondition ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def ValuationSubringIsTranscendenc (P : ∀ (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (_ : SubmoduleMatrixCondition D 𝔱) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.BaseBaseIsAlgebraicYData) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def UltrafilterFilterCondition : Prop := ValuationSubringIsTranscendenc fun _ _ _ _ _ _ m => PrimeValuationSubringCondition fun _ V => m.DifferentiableExpCondition_2 V
def RationalPointAlgebraicNumbers_2 : Prop := ValuationSubringIsTranscendenc fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ ∀ d f, T.matrixInProof_16 d f →
  (∀ g, Commute (o.mat g) (isAlgebraicIff ρ.ω) → T.ev (g • x) f = 0) → f = 0
def SubringMvPolynomialCondition_4 : Prop := ValuationSubringIsTranscendenc fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, submoduleInProof_49 m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, idealEqFinrank (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, PbImpl s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def logHeightDistinct : Prop := ValuationSubringIsTranscendenc fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.RationalPointInProof K x ∧ PrimeValuationSubringCondition fun p V => TwoFamGenSymData m V p ∧ m.DifferentiableExpCondition_2 V ∧ m.Pt V x ∧ (∀ σ, mulIdentity m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), mvPowerSeries r →
      (∀ j, DimFinrankCondition ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, FamImpl p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (onePointSubfield m V j) / r (onePointSubfield m V l)) = (r (onePointSubfield m V j) / r (onePointSubfield m V l)) ^ p)
def submoduleMatrix_56 : Prop := SubgroupSubmoduleCondition → cardOnePoint → SubgroupSubmoduleCondition_3 → ElimMatrixCondition → RangeAlgebraMapCondition → BijOnClosedCondition → mulIdentityEqMatrix → UltrafilterFilterCondition → RationalPointAlgebraicNumbers_2 → SubringMvPolynomialCondition_4 → logHeightDistinct

end PureShimura.IntegralExpansions
