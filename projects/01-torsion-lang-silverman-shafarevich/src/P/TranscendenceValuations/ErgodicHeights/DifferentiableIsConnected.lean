import P.TranscendenceValuations.ErgodicHeights.StdI
import P.TranscendenceValuations.ErgodicHeights.SubmoduleCondition
import P.TranscendenceValuations.ErgodicHeights.BallEncard

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.T
open MvPolynomial MeasureTheory Filter Topology Classical DynamicalSetting ErgodicHeights.A IntermediateField
open ValuationHeightToolkit (colLeSpan algebraicIndependentEqZero totalDegreeEqAeval)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def YPairCondition : Prop := ∀ A : NumberFieldFinrankCondition_4, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : addSubgroupLam d), 2 ≤ d → ∀ x ∈ idealMvPolynomial_9 C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (prodMemF A C x)) ∧ 0 ≤ prodMemF A C x ∧ prodMemF A C (ev C.F x) = d * prodMemF A C x ∧ ∀ c : ℂ, c ≠ 0 → prodMemF A C (c • x) = prodMemF A C x
def PrimeLogCondition_2 : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def NumberFieldSubfieldCondition : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) N (t : Fin N → valuationSubringInProof ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ AlgebraicIndependentIntermediate (t ^ (1 + Q * j)) (idealMvPolynomial_9 p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def CardCondition_2 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) N (t : Fin N → valuationSubringInProof ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ AlgebraicIndependentIntermediate t (idealMvPolynomial_9 p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def CardConditionCondition_23 : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → YPairCondition → PrimeLogCondition_2 → NumberFieldSubfieldCondition → CardCondition_2
def ValuationSubringAevalCondition_6 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → valuationSubringInProof ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (colLeSpan ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def YPairConditionCardConditionCondition : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → YPairCondition → CardCondition_2 → ValuationSubringAevalCondition_6
def DifferentiableCondition_5 : Prop := ValuationSubringAevalCondition_6 → ValuationSubringAevalCondition_5

def IsHomogeneousAevalCondition : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (valuationSubringInProof ι), p.IsPrime → (∃ r, elimInr p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), colLeSpan ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (valuationSubringInProof ι)) r r', elimInr p r → elimInr q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), elimInr (colLeSpan ℂ y) r ↔ algebraicIndependentEqZero ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (AlgImpl S T → algebraicIndependentEqZero ℂ T ≤ algebraicIndependentEqZero ℂ S) ∧ algebraicIndependentEqZero ℂ (S ∪ T) ≤ algebraicIndependentEqZero ℂ S + algebraicIndependentEqZero ℂ T ∧ (∀ U, AlgImpl S T → AlgImpl (S ∪ T) U → AlgImpl S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → algebraicIndependentEqZero ℂ (S ∪ Set.range y) = algebraicIndependentEqZero ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ AlgImpl (S ∪ y '' J) (Set.range y)
def ValuationSubringAevalCondition : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → valuationSubringInProof ι) (f g : valuationSubringInProof ι), aeval y g ≠ 0 → ∀ U ∈ gen (colLeSpan ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → AlgImpl (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def IsDomainIsIntegrallyClosedCondition : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) o, s o = 1 → (∀ a, {x ∈ idealMvPolynomial_9 J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ idealMvPolynomial_9 J, A.h (ev (existsDifferentiableOnMetric ι) x) ≤ c * A.h (ev s x) + c
def YPairConditionNormedAddCommGroup : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → AffineHeightInlIdentityCondition → IdealValuationSubringCondition_3 → ValuationSubringAevalCondition_2 → YPairCondition → IsHomogeneousAevalCondition → ValuationSubringAevalCondition → IsDomainIsIntegrallyClosedCondition
def NormedAddCommGroupNormedSpace_25 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (valuationSubringInProof ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, elimInr p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ idealMvPolynomial_9 p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def IdealValuationSubringCondition_8 {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (valuationSubringInProof ι)) (α : κ → valuationSubringInProof ι) (β : κ' → valuationSubringInProof ι) : Prop := ∃ c : ℝ, ∀ x ∈ idealMvPolynomial_9 p, ‖ev α x‖ ≤ c * ‖ev β x‖
def CharZeroIsAlgClosedCondition_47 : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (valuationSubringInProof ι)) (α : κ → valuationSubringInProof ι) (β : κ' → valuationSubringInProof ι), p.IsPrime →
  (∀ T ∈ gen p, idealMvPolynomial_9 p ⊆ closure T) ∧ ∀ τ, IdealValuationSubringCondition_8 p α β ↔ IdealValuationSubringCondition_8 (idealValuationSubring_3 τ p) (mapDomainEqDegree τ α) (mapDomainEqDegree τ β)
def IdealValuationSubringCondition_6 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι : Type) [Fintype ι] n (p : Ideal (valuationSubringInProof ι)) 𝓕 μ (α β : ℕ → Fin n → valuationSubringInProof ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → SubmoduleTendstoCondition A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (mapDomainEqDegree τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (mapDomainEqDegree τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (mapDomainEqDegree τ (β l)) z‖
def AlgRangeCondition : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), AlgImpl (Set.range a) {f} → ∃ χ : Polynomial (valuationSubringInProof κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : valuationSubringInProof κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (colLeSpan ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (colLeSpan ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def IsTranscendenceBasisAlgebraic : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def AlgebraicIndependentIsAlgebraic_4 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def ValuationSubringOverCondition_4 : Prop := Z.ElimInrCondition_3 fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.HasDerivAtCondition Y D γ
def IsOfFinAddOrderSubmoduleCondition : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), arithmeticAbelianHeights_3 q → (∀ v ≠ 0, 0 < fderivInProof q v) → K.arithmeticActionSubring Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.subMembership q z = h
def ForAllDataMatrixCondition_2 : Prop := K.ForAllDataInProof fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.normLeBoundedContinuousFunction (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.normLeBoundedContinuousFunction (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def DifferentiableSubmoduleCondition : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def submoduleInProof_70 : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  arithmeticAbelianHeights_3 k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def SubmoduleMvPolynomialCondition_4 : Prop := DifferentiableSubmoduleCondition → submoduleInProof_70
def NormedAddCommGroupNormedSpace_26 : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def SubmoduleTransposeCondition : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def SubmoduleCountablCondition : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def idealValuationSubring (x : ι → Ω) : Ideal (valuationSubringInProof ι) := ⨅ a : Ω, colLeSpan ℂ (a • x)
def idealValuationSubring_2 (x : ι → Ω) (c : κ → Ω) : Ideal (valuationSubringInProof (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), colLeSpan ℂ (Sum.elim (a • x) (b • c))
def BallEvalCondition_3 (x : ι → Ω) : Set (ι → ℂ) := {y ∈ idealMvPolynomial_9 (idealValuationSubring x) | y ≠ 0}
def FrameCondition (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ idealMvPolynomial_9 (idealValuationSubring_2 x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def valuationBound_10 (F : ι → valuationSubringInProof ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def ProCondition (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def ProConditionAevalCondition : Prop := ProCondition fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ idealValuationSubring_2 x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ colLeSpan ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = idealValuationSubring_2 x c ∧ colLeSpan ℂ (a • e ∘ x) = idealValuationSubring x ∧ colLeSpan ℂ (b • e ∘ c) = idealValuationSubring c ∧
    algebraicIndependentEqZero ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = algebraicIndependentEqZero ℂ (totalDegreeEqAeval x ∪ totalDegreeEqAeval c) + 2 ∧ algebraicIndependentEqZero ℂ (Set.range (a • e ∘ x)) = algebraicIndependentEqZero ℂ (totalDegreeEqAeval x) + 1 ∧ algebraicIndependentEqZero ℂ (Set.range (b • e ∘ c)) = algebraicIndependentEqZero ℂ (totalDegreeEqAeval c) + 1
def ProConditionCondition_3 : Prop := ProCondition fun {ι κ _ _ _ _ _} x c => ∃ g ∉ idealValuationSubring_2 x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → idealValuationSubring_2 x c ≤ idealValuationSubring_2 x' c' → g ∉ idealValuationSubring_2 x' c' →
  algebraicIndependentEqZero ℂ (totalDegreeEqAeval x' ∪ totalDegreeEqAeval c') + algebraicIndependentEqZero ℂ (totalDegreeEqAeval c) ≤ algebraicIndependentEqZero ℂ (totalDegreeEqAeval x ∪ totalDegreeEqAeval c) + algebraicIndependentEqZero ℂ (totalDegreeEqAeval c') ∧ algebraicIndependentEqZero ℂ (totalDegreeEqAeval x' ∪ totalDegreeEqAeval c') + algebraicIndependentEqZero ℂ (totalDegreeEqAeval x) ≤ algebraicIndependentEqZero ℂ (totalDegreeEqAeval x ∪ totalDegreeEqAeval c) + algebraicIndependentEqZero ℂ (totalDegreeEqAeval x')
def ValuationBoundCondition_4 : Prop := IsHomogeneousAevalCondition → ProConditionAevalCondition → ProConditionCondition_3
def SubmoduleMatrixAlgebraicCondition_2 : Prop := ∀ d (C : addSubgroupLam d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ colLeSpan ℂ y → C.J ≤ idealValuationSubring y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • valuationBound_10 C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • valuationBound_10 C.F (a * n) y) ∧ valuationBound_10 C.F n y ≠ 0 ∧ C.J ≤ colLeSpan ℂ (valuationBound_10 C.F n y) ∧ AlgImpl (totalDegreeEqAeval (valuationBound_10 C.F n y)) (totalDegreeEqAeval y) ∧ AlgImpl (totalDegreeEqAeval y) (totalDegreeEqAeval (valuationBound_10 C.F n y)) ∧ ∀ a : Ω, valuationBound_10 C.F n (a • y) = a ^ d ^ n • valuationBound_10 C.F n y
def AdjoinRangeCondition_12 : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), IrredInlCondition S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ BallEvalCondition_3 x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → IrredInlCondition (BallEvalCondition_3 x) ∧ algebraicIndependentEqZero ℂ (totalDegreeEqAeval x) + 1 = dim (BallEvalCondition_3 x) ∧
  elimInr (idealValuationSubring x) (dim (BallEvalCondition_3 x)) ∧ (∀ P, P ∈ idealValuationSubring x ↔ ∀ y ∈ BallEvalCondition_3 x, eval y P = 0) ∧ (∀ S, IrredInlCondition S → (∀ e (P : valuationSubringInProof _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → BallEvalCondition_3 x = S) ∧
  (∀ d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) n, 2 ≤ d → f.eNNRealIdentity^[n] '' BallEvalCondition_3 x = BallEvalCondition_3 (valuationBound_10 f.F n x)) ∧ ∀ o, x o = 1 → idealMvPolynomial_9 (colLeSpan ℂ x) = {y ∈ BallEvalCondition_3 x | y o = 1} ∧ ∀ T,
    (T ∈ gen (colLeSpan ℂ x) → BallEvalCondition_3 x ⊆ closure (co T)) ∧ (MvPolynomialEvalCondition_8 (co T) (BallEvalCondition_3 x) ↔ ∃ᶠ y in gen (colLeSpan ℂ x), y ∈ co T)
def FrameConditionCondition : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), IrredElimCondition Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ FrameCondition x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → IrredElimCondition (FrameCondition x c) ∧
  algebraicIndependentEqZero ℂ (totalDegreeEqAeval x ∪ totalDegreeEqAeval c) + 2 = dim (FrameCondition x c) ∧ elimInr (idealValuationSubring_2 x c) (dim (FrameCondition x c)) ∧ (∀ P, P ∈ idealValuationSubring_2 x c ↔ ∀ y ∈ FrameCondition x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' FrameCondition x c = BallEvalCondition_3 x ∧ (· ∘ Sum.inr) '' FrameCondition x c = BallEvalCondition_3 c
end ErgodicHeights.T
