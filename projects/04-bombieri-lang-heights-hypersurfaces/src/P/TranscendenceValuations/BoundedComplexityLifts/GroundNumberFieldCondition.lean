import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.MordellLangCurves.TotalDegreeIdeal
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.TranscendenceValuations.UltraproductPlaces.RatFuncMulLtOneOfLtOfLe
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open GrpAlgebraicClosureTheory (affineHeightEqLogHeight)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace BoundedComplexity

def intermediateFieldInProof_43 (K : Type) : PureShimuraBounds.intermediateFieldInProof K := ⟨Unit, fun _ x y => x = y⟩
def intermediateFieldInProof_75 (K : Type) [Field K] : PureShimuraBounds.intermediateFieldInProof K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def FrameElimCondition_2 (P : ∀ (K σ κ : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def CharZeroCondition_5 (P : ∀ (K σ κ : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  FrameElimCondition_2 fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def submoduleInProof_32 {σ K K' : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Field K'] [Algebra AlgebraicClosureCarrier K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, matrixInProof_9 g P → matrixInProof_9 g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def MvPolynomialTotalDegreeCondition_3 : Prop := FrameElimCondition_2 fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ AlgebraicClosureCarrier, matrixInProof_9 g P → (∀ e, matrixInProof_9 g (homogeneousComponent e P)) ∧
    (∀ i, matrixInProof_9 (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ AlgebraicClosureCarrier, (∀ i, matrixInProof_9 g (f i)) → matrixInProof_9 (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ AlgebraicClosureCarrier, (∀ i, matrixInProof_9 g (f i)) → ∀ b ≤ g, matrixInProof_9 (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, matrixInProof_9 (U 1 g) (rename f P)) ∧ ∀ c : σ → AlgebraicClosureCarrier, (∀ i, matrixInProof_2 g (c i)) → matrixInProof_2 (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ AlgebraicClosureCarrier, (∀ l, matrixInProof_9 g (f l)) → matrixInProof_9 (U 1 g) (∑ l, f l) ∧ matrixInProof_9 (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, Bounded g H → matrixInProof_9 (g + 2) (map (algebraMap ℤ AlgebraicClosureCarrier) H)) ∧ {P : MvPolynomial σ AlgebraicClosureCarrier | matrixInProof_9 g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier) | IdealSpanCondition_3 g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, matrixInProof_9 g P ∧ aeval z P = 0) → Exceptional (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent AlgebraicClosureCarrier y → {a | TotalDegreeCondition y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, TotalDegreeCondition y g (w l)) →
    (∀ a, subringInProof_41 g w a → TotalDegreeCondition y (U 1 g) a) ∧ ∀ δ : Derivation AlgebraicClosureCarrier K K, (∀ t, TotalDegreeCondition y g (δ (y t))) → ∀ l, TotalDegreeCondition y (U 1 g) (δ (w l))
def IntermediateFieldUncountable : Prop := CharZeroCondition_5 fun K σ _ _ _ _ _ g => PureShimuraBounds.K.SubringEqvCondition (intermediateFieldInProof_43 K) ∧ PureShimuraBounds.K.SubringEqvCondition (intermediateFieldInProof_75 K) ∧ (Uncountable K → PureShimuraBounds.K.SubringCountableCondition (intermediateFieldInProof_43 K)) ∧
  (∀ c : K, PureShimuraBounds.IsAlgebraicSubringCondition g c → ∃ c', matrixInProof_2 (g + 2) c' ∧ algebraMap AlgebraicClosureCarrier K c' = c) ∧ (∀ c, matrixInProof_2 g c → PureShimuraBounds.IsAlgebraicSubringCondition (U 1 g) (algebraMap AlgebraicClosureCarrier K c)) ∧
  (∀ S : Set (σ → K), (logDet g S → PureShimuraBounds.EqvAddSubmonoidCondition (intermediateFieldInProof_43 K) (U 2 g) fun _ z => z ∈ S) ∧ (PureShimuraBounds.EqvAddSubmonoidCondition (intermediateFieldInProof_43 K) g (fun _ z => z ∈ S) → logDet (U 2 g) S))
def SubringEqvCondition : Prop := CharZeroCondition_5 fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (z : σ → L) (z' : σ → K) (w : κ → L), subringInProof_5 (U 9 g) z z' →
    ∃ w', subringInProof_5 g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → AlgebraicClosureCarrier, (∀ i, matrixInProof_2 (U 9 g) (c i)) ∧ subringInProof_5 g z c) ∧
  (∀ S : Set (σ → AlgebraicClosureCarrier), logDet g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, matrixInProof_2 (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → submoduleInProof_32 (U 9 g) O z O' z' → ∃ w', submoduleInProof_32 g O (Sum.elim z w) O' (Sum.elim z' w')
def NumberFieldFinrankCondition_2 : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, colLeSpan k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, colLeSpan Ω z = p

def UncountableLogDetCondition : Prop := CharZeroCondition_5 fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → logDet g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, IdealSpanCondition_6 (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, matrixInProof_9 (U 15 g) P ∧ map (algebraMap AlgebraicClosureCarrier K) P = f})) ∧
  ∀ V : Submodule AlgebraicClosureCarrier (σ → AlgebraicClosureCarrier), logDet g (V : Set (σ → AlgebraicClosureCarrier)) → V = Submodule.span AlgebraicClosureCarrier {c ∈ V | ∀ i, matrixInProof_2 (U 15 g) (c i)}
def IntermediateFieldGeneralType : Prop := FrameElimCondition_2 fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, logDet g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ AlgebraicClosureCarrier), p.IsPrime ∧ IdealSpanCondition_3 (U 20 g) p ∧ p ≤ colLeSpan AlgebraicClosureCarrier z ∧ ∀ z', subgroupInProof_4 g p z' → z' ∈ S
def SubringIdealCondition : Prop := FrameElimCondition_2 fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), MatrixSymCondition g a → (∀ l, subringInProof_41 g a (b l)) → MatrixSymCondition (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ AlgebraicClosureCarrier), IdealSpanCondition_3 g I → ∀ p ∈ I.minimalPrimes, IdealSpanCondition_3 (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ AlgebraicClosureCarrier), p.IsPrime → (∃ P ∉ p, matrixInProof_9 (U 2 g) P ∧ ∀ Q ∉ p, matrixInProof_9 g Q → Q ∣ P) ∧
    ∃ P ∉ p, matrixInProof_9 (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, matrixInProof_9 g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), IdealSpanCondition_6 g (colLeSpan AlgebraicClosureCarrier a) → IdealSpanCondition_6 (U 20 g) (colLeSpan AlgebraicClosureCarrier (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), MatrixSymCondition g a → Transcendental (adjoin AlgebraicClosureCarrier (Set.range a)) t → MatrixSymCondition (g + 1) fun o : Option σ => o.elim t a
def AlgebraicIndependentMatrixCondition : Prop := FrameElimCondition_2 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent AlgebraicClosureCarrier y → ((∀ l, TotalDegreeCondition y g (a l)) → MatrixSymCondition (U 60 g) a) ∧
  ((∀ l, matrixInProof_16 y g (a l)) → IdealSpanCondition_6 (U 40 g) (colLeSpan AlgebraicClosureCarrier a)) ∧ (MatrixSymCondition g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ proveClosedDistanceConstraints (Set.range y) → TotalDegreeCondition y (U 40 g) (a l))
def CardCondition_2 : Prop := FrameElimCondition_2 fun K σ _ _ _ _ _ g => ∀ a : σ → K, (MatrixSymCondition g a → ∀ c : σ → AlgebraicClosureCarrier, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span AlgebraicClosureCarrier {c' : σ → AlgebraicClosureCarrier | ∑ i, c' i • a i = 0 ∧ ∀ i, matrixInProof_2 (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ AlgebraicClosureCarrier, P.totalDegree ≤ g → MatrixSymCondition g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', matrixInProof_9 (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def ElimValuationSubringCondition : Prop := FrameElimCondition_2 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), MatrixSymCondition g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over AlgebraicClosureCarrier O → valueGroupInProof O a ≤ valueGroupInProof O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → AlgebraicClosureCarrier) (β : κ → AlgebraicClosureCarrier),
    colLeSpan AlgebraicClosureCarrier (Sum.elim a b) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim α β) → (∀ v : NumberField.InfinitePlace AlgebraicClosureCarrier, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : TorCondition, q.v N * valueGroupInProof q.1 α ≤ valueGroupInProof q.1 β) ∧ (α ≠ 0 → affineHeightImpl α ≤ affineHeightImpl β + U 91 g)
def GroundNumberFieldCondition_14 : Prop := (∀ g (a : AlgebraicClosureCarrier), (minpoly ℚ a).natDegree ≤ g → affineHeightEqLogHeight a ≤ g → matrixInProof_2 (U 1 g) a) ∧
  GrpLeadingCoeffNeZeroTheory.subringInProof_3 fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ intermediateFieldAlgebraicNumbers_2 g) → ∃ E : modularFormCard, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, TotalDegreeCondition M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end BoundedComplexity
