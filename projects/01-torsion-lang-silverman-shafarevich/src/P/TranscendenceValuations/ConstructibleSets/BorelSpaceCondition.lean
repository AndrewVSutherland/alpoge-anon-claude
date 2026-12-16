import P.TranscendenceValuations.ErgodicHeights.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def AlgebraicIndependentIntermediate {ι : Type} {ρ : ℕ} (β : Fin ρ → valuationSubringInProof ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def IdealValuationSubringCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ idealMvPolynomial_9 p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ idealMvPolynomial_9 p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ idealMvPolynomial_9 p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → valuationSubringInProof ι) S, AlgebraicIndependentIntermediate β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → valuationSubringInProof ι) (τ : IsUnitCondition) x, ev (mapDomainEqDegree τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (idealMvPolynomial_9 p) ∧ ∀ τ, idealMvPolynomial_9 (idealValuationSubring_3 τ p) = (τ ∘ ·) '' idealMvPolynomial_9 p) ∧
    ∀ (ψ : ExpExpSymCondition ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : IsUnitCondition => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (mapDomainEqDegree τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def IdealValuationSubringCondition_3 : Prop := ∀ (ι : Type) (p : Ideal (valuationSubringInProof ι)), p.IsPrime → ∀ B L M : CoeffConstantZeroCondition p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : CoeffConstantZeroCondition p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : CoeffConstantZeroCondition p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → valuationSubringInProof ι) (s' : κ' → valuationSubringInProof ι), (aevalIdentity_2 p s).FG ∧ (aevalIdentity_2 p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ aevalIdentity_2 p (fun k : κ × κ' => s k.1 * s' k.2) = aevalIdentity_2 p s * aevalIdentity_2 p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → valuationSubringInProof ι), aevalIdentity_2 p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, aevalIdentity_2 p (t i)
def ValuationSubringAevalCondition_2 : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → valuationSubringInProof ι) (b : κ' → valuationSubringInProof ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (ValuationHeightToolkit.totalDegreeEqAeval fun k => aeval y (s k)); let P := ∃ m, Sub (aevalIdentity_2 (ValuationHeightToolkit.colLeSpan ℂ y) b) (aevalIdentity_2 (ValuationHeightToolkit.colLeSpan ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ ValuationHeightToolkit.totalDegreeEqAeval fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def NumberFieldFinrankCondition_111 : Prop := IdealValuationSubringCondition_3 → ValuationSubringAevalCondition_2 → NumberFieldFinrankCondition_2
def matrixInProof_16 {ι : Type} {r : ℕ} (p : Ideal (valuationSubringInProof ι)) (q : Fin (r + 1) → valuationSubringInProof ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), ValuationHeightToolkit.colLeSpan ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (ValuationHeightToolkit.totalDegreeEqAeval fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def ValuationSubringContainsSpecial_2 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ q : Fin (r + 1) → valuationSubringInProof ι, ContainsSpecialLinearImpl p q → ∃ δ, CardSubmoduleCondition (aevalIdentity_2 p q) r δ ∧ matrixInProof_16 p q δ
def ValuationSubringMatrixCondition_3 : Prop := IdealValuationSubringCondition_3 → nonUnitalSubalgebra → ValuationSubringContainsSpecial_2 → ValuationSubringContainsSpecial
def ValuationSubringMatrixCondition_6 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (q : Fin (r + 1) → valuationSubringInProof ι) δ, 0 < δ → matrixInProof_16 p q δ → ∀ g ∉ p, ∃ (w : valuationSubringInProof (Fin r)) (χ : Polynomial (valuationSubringInProof (Fin r))) (a : ι → Polynomial (valuationSubringInProof (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ starIdentity_3 p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (starIdentity_3 p q t)
def MetricSpaceSecondCountableTopology : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def ValuationSubringVolumeCondition : Prop := ∀ r (w : valuationSubringInProof (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def SubalgebraSubringCondition_5 : Prop := ValuationSubringVolumeCondition → ValuationSubringContainsSpecial_2 → ValuationSubringMatrixCondition_6 → MetricSpaceSecondCountableTopology → SubringContainsSpecialLinear_3
def MatrixDetCondition_4 : Prop := ∀ (A : NumberFieldFinrankCondition_4) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let differentiableOnGtEval := fun τ : IsUnitCondition => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable differentiableOnGtEval A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ differentiableOnGtEval τ) ∧ ∫ τ, differentiableOnGtEval τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def NumberFieldMulVecCondition : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (A : NumberFieldFinrankCondition_4) (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι), ContainsSpecialLinearImpl p s → ∃ (c : ℕ) (g : valuationSubringInProof ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → valuationSubringInProof ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ AlgebraicIndependentIntermediate (β e) (idealMvPolynomial_9 p) ∧ ∀ y ∈ idealMvPolynomial_9 p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : CoeffConstantZeroCondition p) (u : ℕ), Sub B (aevalIdentity_2 p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * aevalIdentity_2 p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def zilberPinkConjectureEqToL {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def LogFactorialCondition_7 : Prop := ∀ (A : NumberFieldFinrankCondition_4) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, zilberPinkConjectureEqToL e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def SubmoduleSpanCondition_48 : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, zilberPinkConjectureEqToL e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def LogCardCondition_7 : Prop := IdealValuationSubringCondition_2 → IdealValuationSubringCondition_3 → IntegrableLogCondition → NumberFieldMulVecCondition → LogFactorialCondition_7 → SubmoduleSpanCondition_48 → CardFiniteDimensionalCondition
def LogCardCondition_8 : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def MeasureNNRealCondition : Prop := SubgroupMvPolynomialCondition_4 → LogCardCondition_8 → IsCompactSpanBoundCondition
def MeasureNNRealCondition_4 : Prop := IdealValuationSubringCondition_2 → IdealValuationSubringCondition_3 → IntegrableLogCondition → MatrixDetCondition_4 → NumberFieldMulVecCondition → IsCompactSpanBoundCondition → ValuationSubringContainsSpecial_4
def MeasureNNRealCondition_2 : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → ValuationSubringContainsSpecial_4 → IntermediateFieldGeneralType
def MeasureNNRealCondition_3 : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, mvPowerSeries ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : IsUnitCondition, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def ValuationSubringContainsSpecial_6 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (q : Fin (r + 1) → valuationSubringInProof ι) δ ν c (m : PriorityBleLeOfBleEqTrueBleClass ι), ContainsSpecialLinearImpl p q → CardSubmoduleCondition (aevalIdentity_2 p q) r δ → mvPowerSeries ν c → (∀ τ, IsProbabilityMeasureMeasurableSet (idealValuationSubring_3 τ p) (mapDomainEqDegree τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (idealMvPolynomial_9 (idealValuationSubring_3 τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ idealMvPolynomial_9 p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : NumberFieldFinrankCondition_4, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : ExpExpSymCondition ι) (τ : IsUnitCondition), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def BorelSpaceCondition : Prop := ValuationSubringVolumeCondition → IdealValuationSubringCondition_2 → IntegrableLogCondition → ElimInrValuationSubringCondition → SubringContainsSpecialLinear_3 → MetricSpaceSecondCountableTopology → MeasureNNRealCondition_3 → ValuationSubringContainsSpecial_6
def BorelSpaceCondition_2 : Prop := IdealValuationSubringCondition_2 → ValuationSubringContainsSpecial_6 → ValuationSubringContainsSpecial_3
end ErgodicHeights.A
