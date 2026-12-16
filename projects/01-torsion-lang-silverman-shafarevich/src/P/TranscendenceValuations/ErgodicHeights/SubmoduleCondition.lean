import P.TranscendenceValuations.ErgodicHeights.NeBotIsPrime
import P.TranscendenceValuations.ConstructibleSets.BorelSpaceCondition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure subalgebraInProof_3 (A : NumberFieldFinrankCondition_4) {ι κ : Type} [Fintype κ] (p : Ideal (valuationSubringInProof ι)) (d : ℕ) (S : ℕ → κ → valuationSubringInProof ι) (η : (ι → ℂ) → ℝ) (g : valuationSubringInProof ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (aevalIdentity_2 p (S 0) ^ d ^ l) (aevalIdentity_2 p (S l)) ∧ aevalIdentity_2 p (S l) ≤ aevalIdentity_2 p (S 0) ^ d ^ l
  ht : ∀ x ∈ idealMvPolynomial_9 p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def MatrixLogAddSubgroupCondition : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → addSubgroupLam d) (s : ∀ i, (C i).κ → valuationSubringInProof ι),
  (∀ (τ : IsUnitCondition) l z k, ev (mapDomainEqDegree τ (evalEqSum C s l)) z k = ∏ i, (ev (mapDomainEqDegree τ (C i).F))^[l] (ev (mapDomainEqDegree τ (s i)) z) (k i)) ∧ ∀ p : Ideal (valuationSubringInProof ι), p.IsPrime → subringInProof_3 p C s →
    let η := fun x => ∑ i, prodMemF A (C i) (ev (s i) x); ∃ g c, subalgebraInProof_3 A p d (evalEqSum C s) η g c ∧ ∀ p' : Ideal (valuationSubringInProof ι), p ≤ p' → g ∉ p' → smImpl A p' C s = gen p' ⊓ comap η (𝓝 0)
def BindCondition : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → submoduleInProof_44 → IdealValuationSubringCondition_3 → NumberFieldFinrankCondition_2 → MatrixLogAddSubgroupCondition → CardFiniteDimensionalCondition → MvPolynomialEvalCondition_4
def ValuationSubringIsHomogeneous : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → valuationSubringInProof κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (grImpl F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * grImpl F d x| ≤ c ∧ grImpl F d (ev F x) = d * grImpl F d x ∧ ∀ a : ℂ, a ≠ 0 → grImpl F d (a • x) = grImpl F d x + Real.log ‖a‖
abbrev submoduleInProof_39 (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def CharPPerfectFieldCondition (P : ∀ (_ : NumberFieldFinrankCondition_4) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (valuationSubringInProof ι) → ℕ → ℕ → (ℕ → κ → valuationSubringInProof ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : NumberFieldFinrankCondition_4) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (valuationSubringInProof ι)) r d (S : ℕ → κ → valuationSubringInProof ι) η g c, elimInr p r → subalgebraInProof_3 A p d S η g c → ContainsSpecialLinearImpl p (S 0) → P A p r d S η
def ContainsSpecialLinearAevalIdentity_2 : Prop := CharPPerfectFieldCondition fun _ _ _ _ _ p r d S _ => (∀ j, ContainsSpecialLinearImpl p (S j) ∧ ∀ δ, CardSubmoduleCondition (aevalIdentity_2 p (S 0)) r δ → CardSubmoduleCondition (aevalIdentity_2 p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : CoeffConstantZeroCondition p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (aevalIdentity_2 p (S j) ^ u)
def ValuationSubringMeasurableCondition : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → valuationSubringInProof ι) (c : IsUnitCondition → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, ExpExpSymCondition.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = valuationStrictBound_2 u b t) ∧ (∀ S T, TendstoIioCondition S → TendstoIioCondition T → TendstoIioCondition (S ∪ T)) ∧ (∀ S T, S ⊆ T → TendstoIioCondition T → TendstoIioCondition S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, TendstoIioCondition {n | δ < a n}) → Tendsto (eNNRealLeBall · a) atTop (𝓝 0)
def IdealValuationSubringCondition_11 : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) (q : κ' → valuationSubringInProof ι) n (τ : IsUnitCondition), aevalIdentity_2 p s ^ (n + 1) ≤ aevalIdentity_2 p q * aevalIdentity_2 p s ^ n →
    ∃ c : ℝ, ∀ z ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p), ‖ev (mapDomainEqDegree τ s) z‖ ≤ c * ‖ev (mapDomainEqDegree τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def MeasureGenCondition : Prop := CharPPerfectFieldCondition fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → CardSubmoduleCondition (aevalIdentity_2 p (S 0)) r δ → mvPowerSeries ν c → ∃ b : ℝ, ∀ l (a : submoduleInProof_39 r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : PriorityBleLeOfBleEqTrueBleClass ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ ContainsSpecialLinearImpl p q ∧ (∃ n, aevalIdentity_2 p (S l) ^ (n + 1) ≤ aevalIdentity_2 p q * aevalIdentity_2 p (S l) ^ n) ∧ (∀ τ, IsProbabilityMeasureMeasurableSet (idealValuationSubring_3 τ p) (mapDomainEqDegree τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ idealValuationSubring_3 τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, SubmoduleGenCondition A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def valuationSubringInProof_5 {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def MeasureIsProbabilityMeasureCondition : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → valuationSubringInProof_5 m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def SqrtValuationSubringCondition : Prop := CharPPerfectFieldCondition fun A ι _ _ _ p _ d S _ => (∀ ψ : ExpExpSymCondition ι, ∃ c : ℝ, ∀ j η m m', SubmoduleGenCondition A p (S j) η m → SubmoduleGenCondition A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : valuationSubringInProof ι, ∃ c : ℝ, ∀ η m (b : ℕ), SubmoduleGenCondition A p (S 0) η m → (∫ τ, ∫ z, ExpExpSymCondition.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def MeasurableSpaceMeasureCondition_19 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, valuationStrictBound_2 u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ valuationSubringInProof_5 (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ valuationSubringInProof_5 (fun l => m l (a l) ω) μ
def ValuationSubringContainsSpecial_5 : Prop := ElimInrCondition_3 fun ι _ p _ => ∀ (A : NumberFieldFinrankCondition_4) (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) η (m : ℕ → PriorityBleLeOfBleEqTrueBleClass ι) (μ : PriorityBleLeOfBleEqTrueBleClass ι), ContainsSpecialLinearImpl p s → (∀ l, SubmoduleGenCondition A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ valuationSubringInProof_5 (m · τ) (μ τ) ∧ ∀ g ∉ idealValuationSubring_3 τ p, m 0 τ {z | eval z g = 0} = 0) →
    SubmoduleGenCondition A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ idealValuationSubring_3 τ p, μ τ {z | eval z g = 0} = 0
def ValuationSubringMeasurableCondition_2 : Prop := CharPPerfectFieldCondition fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, SubmoduleGenCondition A p (S j) c μ) → ∀ (ψ : ExpExpSymCondition ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → valuationSubringInProof ι) (g : valuationSubringInProof ι), g ∉ p ∧ AlgebraicIndependentIntermediate β (idealMvPolynomial_9 p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, AlgebraicIndependentIntermediate β T → (∀ x ∈ T, x ∈ idealMvPolynomial_9 p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, completionIdentity A μ χ ψ x ≤ δ
def NNRealIsCompactCondition : Prop := IsCompactNNRealCondition → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (submoduleInProof_39 r κ l), (∀ᶠ l in atTop, Fintype.card (submoduleInProof_39 r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, submoduleInProof_39 r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def MeasurableSpaceCondition : Prop := IdealValuationSubringCondition_2 → IdealValuationSubringCondition_3 → ContainsSpecialLinearAevalIdentity_2 → ValuationSubringMeasurableCondition → IdealValuationSubringCondition_11 → ElimInrValuationSubringCondition → IsCompactNNRealCondition → MatrixLogAddSubgroupCondition → ValuationSubringIsHomogeneous → MeasureGenCondition → SqrtValuationSubringCondition → MeasurableSpaceMeasureCondition_19 → ValuationSubringContainsSpecial_5 → ValuationSubringMeasurableCondition_2 → NNRealIsCompactCondition → SubmoduleCompletionMeasureCondition
def MeasurableSpaceMeasureCondition_15 : Prop := IdealValuationSubringCondition_2 → ValuationSubringMeasurableCondition → ProbabilityMeasureMeasureCondition → GenNeBotCondition
def MeasurableSpaceMeasureCondition_11 : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → ValuationSubringIdealCondition_5
def MeasurableSpaceMeasureCondition_7 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → TendstoIioCondition Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, valuationStrictBound_2 u b t z ∂m n ω - ∫ z, valuationStrictBound_2 u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, TendstoIioCondition {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, eNNRealLeBall (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => eNNRealLeBall (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def IsProbabilityMeasureCondition : Prop := IdealValuationSubringCondition_2 → ValuationSubringMeasurableCondition → IntegrableLogCondition → AffineHeightInlIdentityCondition → IdealValuationSubringCondition_3 → MatrixLogAddSubgroupCondition → GenNeBotCondition → ValuationSubringMeasurableCondition_2 → ValuationSubringIdealCondition_5 → MeasurableSpaceMeasureCondition_7 → NumberFieldSubmoduleCondition

def ValuationSubringCondition_4 (P : ∀ (_ : NumberFieldFinrankCondition_4) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → addSubgroupLam d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : NumberFieldFinrankCondition_4) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → addSubgroupLam d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ ValuationHeightToolkit.colLeSpan ℂ (y i)) → P A C y
def SubringSpanBoundCondition : Prop := ValuationSubringCondition_4 fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → valuationSubringInProof ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  subringInProof_3 (ValuationHeightToolkit.colLeSpan ℂ x) C s ∧ ((smImpl A (ValuationHeightToolkit.colLeSpan ℂ x) C s).NeBot ↔ MatrixDerivationCondition A C y)
def NatAbsCondition_2 : Prop := ElimInrCondition_3 fun ι _ p _ => ∀ A : NumberFieldFinrankCondition_4, ∃ c, ∃ᶠ x in gen p, A.h (ev (existsDifferentiableOnMetric ι) x) ≤ c
def RangeGenCondition : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  ValuationHeightToolkit.algebraicIndependentEqZero ℂ (Set.range x ∪ Set.range y) = ValuationHeightToolkit.algebraicIndependentEqZero ℂ (Set.range x) + ValuationHeightToolkit.algebraicIndependentEqZero ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (ValuationHeightToolkit.colLeSpan ℂ x), a ∈ S) → (∃ᶠ b in gen (ValuationHeightToolkit.colLeSpan ℂ y), b ∈ T) →
    ∃ᶠ z in gen (ValuationHeightToolkit.colLeSpan ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def SubmoduleCondition_83 : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → AffineHeightInlIdentityCondition → submoduleInProof_44 → IsAlgClosedDenCondition → NumberFieldFinrankCondition_2 → ValuationSubringAevalCondition_2 → IdealValuationSubringCondition_3 → MvPolynomialEvalCondition_4 → SubringSpanBoundCondition → NatAbsCondition_2 → RangeGenCondition → SubringCondition_14
end ErgodicHeights.A
