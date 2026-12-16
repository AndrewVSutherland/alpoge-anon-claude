import P.TranscendenceValuations.ErgodicHeights.SubmoduleCondition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting
def Jm {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → addSubgroupLam d) (z : ∀ i, (C i).κ → Ω) : Set (valuationSubringInProof (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def submoduleInProof_4 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → addSubgroupLam d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def IsWeightedHomogeneousSingleCondition_2 : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → addSubgroupLam d) (o : ∀ i, (C i).κ) (g : valuationSubringInProof (Σ i, (C i).κ)), ∃ (g' : valuationSubringInProof (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def UpdateSubmoduleCondition : Prop := ValuationSubringCondition_4 fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), MatrixDerivationCondition A C y → MatrixDerivationCondition A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → Jm C z = Jm C y → MatrixDerivationCondition A C y → MatrixDerivationCondition A C z) ∧ (∀ i, MatrixDerivationCondition A C y ↔ MatrixDerivationCondition A C (Function.update y i (submoduleInProof_4 C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (MatrixDerivationCondition A C y ↔ ∀ i, (C i).submoduleInProof_22 (x i))
def SubringAlgCondition : Prop := ValuationSubringCondition_4 fun A I _ _ _ _ _ C y => let subringInProof_5 := fun S : Set I => MatrixDerivationCondition A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, ValuationHeightToolkit.totalDegreeEqAeval (y i)
  ∀ S T, subringInProof_5 S → subringInProof_5 T → (AlgImpl (R (S ∩ T)) (R S) ∨ ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R (S ∪ T)) = ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R S) + ValuationHeightToolkit.algebraicIndependentEqZero ℂ (R T)) → subringInProof_5 (S ∪ T)
def SubmoduleAlgCondition_3 : Prop := ValuationSubringCondition_4 fun A _ _ _ _ _ _ C y => ∀ n > 0, Jm C (submoduleInProof_4 C n y) = Jm C y → MatrixDerivationCondition A C y
def SubmoduleAlgCondition_4 : Prop := ValuationSubringCondition_4 fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, Jm C (submoduleInProof_4 C (a + n) y) = Jm C z) →
  AlgImpl (⋃ i ∈ S, ValuationHeightToolkit.totalDegreeEqAeval (z i)) (⋃ i, ValuationHeightToolkit.totalDegreeEqAeval (z i)) → (MatrixDerivationCondition A (fun i : S => C i) fun i => y i) → MatrixDerivationCondition A C y
theorem inlInr_136 (a : UpdateSubmoduleCondition) (b : SubringAlgCondition) (c : SubmoduleAlgCondition_3) (e : SubmoduleAlgCondition_4) : SubringCondition_14 := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def IsAlgClosedCondition_2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : MvPolynomialIsHomogeneousAlgebraic k N d) Y, IrredInlCondition Y → ∃ (f' : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.eNNRealIdentity (j ∘ x) = j ∘ f.eNNRealIdentity x) ∧ IrredInlCondition Y' ∧ (∀ P, MvPolynomialEvalCondition_8 P Y → MvPolynomialEvalCondition_8 ((j ∘ ·) '' P) Y') ∧ (MvPolynomialEvalCondition_8 f'.cardLeFinrank Y' → MvPolynomialEvalCondition_8 f.cardLeFinrank Y)
def IsWeightedHomogeneousCondition_2 : Prop := IsAlgClosedCondition_2 → HImageDisjointAckConditionCondition
end ErgodicHeights.A
