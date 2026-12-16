import P.TranscendenceValuations.ErgodicHeights.ContainsSpecialLinear
import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
noncomputable section
namespace subgroupInProof_32.LiminfLimUnderTheory
open MvPolynomial MeasureTheory Filter Topology DynamicalSetting ErgodicHeights.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def AevalMatrixCondition (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def ZsImpl (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def matrixInProof_44 (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def Bd (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ AevalMatrixCondition T
def MvPolynomialEvalCondition_6 (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def IsHomogeneousIsNoetherianRing (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def IsNoetherianRingMonomialOrder : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def IsAlgClosedMvPolynomialCondition : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → Bd C ((· ∘ π) '' ZsImpl q w)
def MeasurableSpaceMeasureCondition_12 : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def LogHeightCondition : Prop := ∀ (A : MeasureIsProbabilityMeasureData) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def NumberFieldCondition_11 : Prop := ∃ (A : MeasureIsProbabilityMeasureData) (j : AlgebraicClosureCarrier →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → AlgebraicClosureCarrier), x ≠ 0 → heightImpl x = A.h (j ∘ x)
structure UltrafilterTopAtTopLiminfData where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → AlgebraicClosureCarrier
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure dualNumber extends UltrafilterTopAtTopLiminfData where
  gEqInl : ∀ y : ℕ → AlgebraicClosureCarrier, (∃ B, ∀ᶠ i in U, heightImpl ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure subfieldInProof_3 extends dualNumber where
  A : MeasureIsProbabilityMeasureData
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => heightImpl (r i ∘ x)) U (𝓝 (A.h x))
def UltrafilterTopAtTopLiminfData.mvPolynomialInProof_3 (L : UltrafilterTopAtTopLiminfData) (i : ℕ) {ι : Type} (P : valuationSubringInProof ι) : MvPolynomial ι AlgebraicClosureCarrier := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def ContainsSpecialLinearNcardCondition : Prop := Nonempty dualNumber
def SubfieldValuationSubringCondition_2 : Prop := Nonempty subfieldInProof_3
def ValuationSubringMvPolynomial_8 : Prop := NumberFieldCondition_11 → IntegrableLogCondition → MeasurableSpaceMeasureCondition_6 → MeasurableSpaceMeasureCondition_12 → ContainsSpecialLinearNcardCondition → SubfieldValuationSubringCondition_2
def SubringIsAlgebraicCondition : Prop := ∀ L : UltrafilterTopAtTopLiminfData, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : valuationSubringInProof ι), (∀ i, (∀ m, (L.mvPolynomialInProof_3 i P).coeff m = L.r i (P.coeff m)) ∧ (L.mvPolynomialInProof_3 i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.mvPolynomialInProof_3 i P).IsHomogeneous e) ∧ (∀ a, L.mvPolynomialInProof_3 i (C a : valuationSubringInProof ι) = C (L.r i a)) ∧ ∀ j, L.mvPolynomialInProof_3 i (X j : valuationSubringInProof ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.mvPolynomialInProof_3 i (P + Q) = L.mvPolynomialInProof_3 i P + L.mvPolynomialInProof_3 i Q ∧ L.mvPolynomialInProof_3 i (P - Q) = L.mvPolynomialInProof_3 i P - L.mvPolynomialInProof_3 i Q ∧ L.mvPolynomialInProof_3 i (P * Q) = L.mvPolynomialInProof_3 i P * L.mvPolynomialInProof_3 i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.mvPolynomialInProof_3 i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → valuationSubringInProof κ), ∀ᶠ i in L.U, L.mvPolynomialInProof_3 i (bind₁ s P) = bind₁ (L.mvPolynomialInProof_3 i ∘ s) (L.mvPolynomialInProof_3 i P)
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) AlgebraicClosureCarrier, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) AlgebraicClosureCarrier)
def ValuationSubringMvPolynomial_6 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → valuationSubringInProof ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → valuationSubringInProof (κ c)) (v : ∀ c, valuationSubringInProof (κ c)), ZsImpl P w ⊆ ⋃ c, (· ∘ π c) '' ZsImpl (Q c) (v c) →
    ∀ᶠ i in L.U, ZsImpl (L.mvPolynomialInProof_3 i ∘ P) (L.mvPolynomialInProof_3 i w) ⊆ ⋃ c, (· ∘ π c) '' ZsImpl (L.mvPolynomialInProof_3 i ∘ Q c) (L.mvPolynomialInProof_3 i (v c))
def ValuationSubringCondition_2 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → valuationSubringInProof ι) w (Q : β → valuationSubringInProof κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ ZsImpl P w, x ∘ a ∈ AevalMatrixCondition ((· ∘ a') '' {z ∈ ZsImpl Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ P) (L.mvPolynomialInProof_3 i w), x ∘ a ∈ AevalMatrixCondition ((· ∘ a') '' {z ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ Q) (L.mvPolynomialInProof_3 i v) | z ∘ b' = x ∘ b})
def MvPolynomialCardCondition_6 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι α : Type) [Fintype ι] [Finite α] (q : α → valuationSubringInProof ι) w, MvPolynomialEvalCondition_6 (ZsImpl q w) → ∀ᶠ i in L.U, MvPolynomialEvalCondition_6 (ZsImpl (L.mvPolynomialInProof_3 i ∘ q) (L.mvPolynomialInProof_3 i w))
def LieCardCondition : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι α : Type) [Fintype ι] [Finite α] (q : α → valuationSubringInProof ι) w, ∀ᶠ i in L.U, dim (ZsImpl (L.mvPolynomialInProof_3 i ∘ q) (L.mvPolynomialInProof_3 i w)) = dim (ZsImpl q w)
def SubmonoidCondition : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι α : Type) [Fintype ι] [Finite α] (q : α → valuationSubringInProof ι) w (T : Set (ι → ℂ)) D, ZsImpl q w ⊆ AevalMatrixCondition T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι AlgebraicClosureCarrier, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) (L.mvPolynomialInProof_3 i w), eval x A = 0
def AffineHeightSubfieldCondition : Prop := ∀ (L : dualNumber) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → valuationSubringInProof ι) (s : κ → valuationSubringInProof ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → AlgebraicClosureCarrier, x ≠ 0 → (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x ≠ 0 → heightImpl (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x) ≤ e * heightImpl x + c) ∧ (IsHomogeneousIsNoetherianRing q → (∀ y ∈ ZsImpl q 1, matrixInProof_44 s y = 0 → y = 0) → x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1 →
    matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x ≠ 0 ∧ e * heightImpl x ≤ heightImpl (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x) + c)
def aevalIdentity_28 {κ : Type} [Finite κ] (F : κ → MvPolynomial κ AlgebraicClosureCarrier) (d : ℕ) (x : κ → AlgebraicClosureCarrier) : ℝ := limUnder atTop fun l : ℕ => heightImpl ((matrixInProof_44 F)^[l] x) / (d : ℝ) ^ l
def ValuationSubringIsHomogeneous_3 : Prop := ∀ (L : dualNumber) (κ α : Type) [Fintype κ] [Finite α] d (q : α → valuationSubringInProof κ) (F : κ → valuationSubringInProof κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsHomogeneousIsNoetherianRing q →
  (∀ y ∈ ZsImpl q 1, matrixInProof_44 F y ∈ ZsImpl q 1 ∧ (matrixInProof_44 F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.mvPolynomialInProof_3 i ∘ F; ∀ x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1, x ≠ 0 → matrixInProof_44 G x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1 ∧ matrixInProof_44 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => heightImpl ((matrixInProof_44 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (aevalIdentity_28 G d x)) ∧ |heightImpl x - aevalIdentity_28 G d x| ≤ c ∧ 0 ≤ aevalIdentity_28 G d x ∧ aevalIdentity_28 G d (matrixInProof_44 G x) = d * aevalIdentity_28 G d x ∧
      ∀ t : AlgebraicClosureCarrier, t ≠ 0 → aevalIdentity_28 G d (t • x) = aevalIdentity_28 G d x
def ValuationSubringIsHomogeneous_4 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → valuationSubringInProof ι) (s : κ → valuationSubringInProof ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → AlgebraicClosureCarrier, x ≠ 0 → (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x ≠ 0 → heightImpl (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x) ≤ e * heightImpl x + c) ∧ (IsHomogeneousIsNoetherianRing q → (∀ y ∈ ZsImpl q 1, matrixInProof_44 s y = 0 → y = 0) → x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1 →
    matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x ≠ 0 ∧ e * heightImpl x ≤ heightImpl (matrixInProof_44 (L.mvPolynomialInProof_3 i ∘ s) x) + c)
def ValuationSubringIsHomogeneous_6 : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (κ α : Type) [Fintype κ] [Finite α] d (q : α → valuationSubringInProof κ) (F : κ → valuationSubringInProof κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsHomogeneousIsNoetherianRing q →
  (∀ y ∈ ZsImpl q 1, matrixInProof_44 F y ∈ ZsImpl q 1 ∧ (matrixInProof_44 F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.mvPolynomialInProof_3 i ∘ F; ∀ x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1, x ≠ 0 → matrixInProof_44 G x ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) 1 ∧ matrixInProof_44 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => heightImpl ((matrixInProof_44 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (aevalIdentity_28 G d x)) ∧ |heightImpl x - aevalIdentity_28 G d x| ≤ c ∧ 0 ≤ aevalIdentity_28 G d x ∧ aevalIdentity_28 G d (matrixInProof_44 G x) = d * aevalIdentity_28 G d x ∧
      ∀ t : AlgebraicClosureCarrier, t ≠ 0 → aevalIdentity_28 G d (t • x) = aevalIdentity_28 G d x
def subringInProof_5 (A : MeasureIsProbabilityMeasureData) {N d : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), MvPolynomialEvalCondition_8 {x | ∀ᶠ l in atTop, A.h (f.eNNRealIdentity^[l] x) ≤ ε * d ^ l} Z
def IsDomainFiniteTypeCondition : Prop := ∀ (L : UltrafilterTopAtTopLiminfData) (A : MeasureIsProbabilityMeasureData) N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) n (q : Fin n → valuationSubringInProof (Fin (N + 1))), 2 ≤ d → IsHomogeneousIsNoetherianRing q → IrredInlCondition (ZsImpl q 1 \ {0}) →
  subringInProof_5 A f (ZsImpl q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (ZsImpl q w).Nonempty ∧ ∀ y ∈ ZsImpl q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, ZsImpl (L.mvPolynomialInProof_3 i ∘ q) (L.mvPolynomialInProof_3 i w) ⊆ AevalMatrixCondition {z ∈ ZsImpl (L.mvPolynomialInProof_3 i ∘ q) (L.mvPolynomialInProof_3 i w) | aevalIdentity_28 (L.mvPolynomialInProof_3 i ∘ f.F) d z ≤ C * aevalIdentity_28 (L.mvPolynomialInProof_3 i ∘ f.F) d (L.r i ∘ y) + δ}
end subgroupInProof_32.LiminfLimUnderTheory
