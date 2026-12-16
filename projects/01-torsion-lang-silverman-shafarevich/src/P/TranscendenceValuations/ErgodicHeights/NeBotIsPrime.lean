import P.TranscendenceValuations.ErgodicHeights.ContainsSpecialLinear
import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def DerivationSubringCondition (P : ∀ (_ : NumberFieldFinrankCondition_4) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (valuationSubringInProof ι) → ℕ → ∀ C : I → addSubgroupLam d, (∀ i, (C i).κ → valuationSubringInProof ι) → Prop) : Prop :=
  ∀ (A : NumberFieldFinrankCondition_4) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (valuationSubringInProof ι)) r (C : I → addSubgroupLam d) s, elimInr p r → subringInProof_3 p C s → (smImpl A p C s).NeBot → P A p r C s
def MvPolynomialEvalCondition_4 : Prop := DerivationSubringCondition fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), ContainsSpecialLinearImpl p (evalEqSum (C ∘ f) (fun i => s (f i)) 0) →
  smImpl A p (C ∘ f) (fun i => s (f i)) = smImpl A p C s
def SubmoduleCompletionMeasureCondition : Prop := DerivationSubringCondition fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, ContainsSpecialLinearImpl p (evalEqSum C s 0) → CardSubmoduleCondition (aevalIdentity_2 p (evalEqSum C s 0)) r δ → mvPowerSeries ν c →
  ∃ μ, SubmoduleTendstoCondition A p (smImpl A p C s) μ ∧ ∀ᵐ τ ∂A.P, EvalIsCompactCondition p C s τ ν δ (μ τ)
def GenNeBotCondition : Prop := ElimInrCondition_3 fun ι _ p _ => ∀ (A : NumberFieldFinrankCondition_4) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → SubmoduleTendstoCondition A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → valuationSubringInProof ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → SubmoduleGenCondition A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → SubmoduleTendstoCondition A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (mapDomainEqDegree τ a) z) = μ' τ
def ValuationSubringIdealCondition_5 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → valuationSubringInProof ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (valuationSubringInProof ι), p.IsPrime →
  SpanCoeffCondition c p → (∃ᶠ y in gen p, A.h (ev (existsDifferentiableOnMetric ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def NumberFieldSubmoduleCondition : Prop := DerivationSubringCondition fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (valuationSubringInProof ι)) (μ' : ℕ → PriorityBleLeOfBleEqTrueBleClass ι) (D : ℕ → IsUnitCondition → ℝ≥0∞),
  ContainsSpecialLinearImpl p (evalEqSum C s 0) → SubmoduleTendstoCondition A p (smImpl A p C s) μ → TendstoIioCondition Sᶜ → (∀ g ∉ p, TendstoIioCondition {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ SpanCoeffCondition c (p' n) ∧ (smImpl A (p' n) C s).NeBot ∧ SubmoduleTendstoCondition A (p' n) (smImpl A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, eNNRealLeBall (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => eNNRealLeBall (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def AlgImpl {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def SubringCondition_14 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → addSubgroupLam d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ ValuationHeightToolkit.colLeSpan ℂ (y i)) → let subringInProof_5 := fun S : Set I => MatrixDerivationCondition A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, ValuationHeightToolkit.totalDegreeEqAeval (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : valuationSubringInProof (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), MatrixDerivationCondition A C y → MatrixDerivationCondition A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → MatrixDerivationCondition A C y → MatrixDerivationCondition A C z) ∧ (∀ i, MatrixDerivationCondition A C y ↔ MatrixDerivationCondition A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, subringInProof_5 S → subringInProof_5 T → AlgImpl (R (S ∩ T)) (R S) → subringInProof_5 (S ∪ T)) ∧ (∀ S T, subringInProof_5 S → subringInProof_5 T → ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R (S ∪ T)) = ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R S) + ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R T) → subringInProof_5 (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (MatrixDerivationCondition A C y ↔ ∀ i, (C i).submoduleInProof_22 (x i))) ∧ (∀ n > 0, J (F n y) = J y → MatrixDerivationCondition A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → AlgImpl (⋃ i ∈ S, ValuationHeightToolkit.totalDegreeEqAeval (z i)) (⋃ i, ValuationHeightToolkit.totalDegreeEqAeval (z i)) → subringInProof_5 S → MatrixDerivationCondition A C y
open DynamicalSetting
abbrev distBound_5 {M D : ℕ} (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) : addSubgroupLam D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ ValuationHeightToolkit.colLeSpan ℂ _), fun _ _ => (bot_le : ⊥ ≤ ValuationHeightToolkit.colLeSpan ℂ _), fun x _ h => θ.hYEqZero x (congrFun h)⟩
def DistBoundValuationSubringCondition (A : NumberFieldFinrankCondition_4) {M D : ℕ} (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, MvPolynomialEvalCondition_8 {x : Fin (M + 1) → ℂ | prodMemF A (distBound_5 θ) x < ε} S
def ValuationSubringIdealCondition_8 : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → HomogeneousTorsionCondition f Y → MvPolynomialEvalCondition_8 f.cardLeFinrank Y
def ValuationSubringIdealCondition_7 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → valuationSubringInProof ι) (p : Ideal (valuationSubringInProof ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (valuationSubringInProof ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def AtTopSubmoduleCondition : Prop := ∀ d (C : addSubgroupLam d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (d ^ j), ∀ x ∈ idealMvPolynomial_9 C.J, θ.eNNRealIdentity (x ∘ e) = (ev C.F)^[j] x ∘ e
def SubmoduleCondition_4 : Prop := ∀ A N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → DistBoundValuationSubringCondition A f Y → HomogeneousTorsionCondition f Y
def HImageDisjointAckConditionCondition : Prop := NumberFieldHeightCondition → submoduleInProof_44 → SubmoduleCondition_4 → ValuationSubringIdealCondition_8 → DimConditionCondition_2 ∧ DimConditionCondition

end ErgodicHeights.A
