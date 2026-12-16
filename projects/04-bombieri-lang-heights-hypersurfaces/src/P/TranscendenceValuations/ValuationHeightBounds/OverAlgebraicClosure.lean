import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.DualDerivationBases.PosLogLogHeight

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField Set
open Filter hiding map
open UniformBounds (CharZeroCondition_5 IsAlgClosedCharZeroCondition_5 DerivationSubringCondition IsTranscendenceBasisValuation ht)
open SmoothHypersurfaces.EffectiveFormImpl (affineHeightIdeal)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open FunctionFieldHeights (PlaceImpl IrreducibleSubmoduleCondition asIdealEqP)
open Fintype (card)
section uniformMordellCountSharpEqRoot
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def genIdentity (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def IsPrimitiveRootCondition (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def eyImpl (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def aevalEqPolynomial_2 (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def constantCoeffEqAdd (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def subringInProof_34 (v : PlaceImpl k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.WithTopCondition (α j - algebraMap k K (t j)) 1
def SubmoduleParSubalgebraMatrixBindData (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IrreducibleSubmoduleCondition k E) (α : ν → E) (v v' : PlaceImpl k E), subringInProof_34 v α x ∧ subringInProof_34 v' α x' ∧ ∀ w t, subringInProof_34 w α t → t ∈ X
variable (k) (y : ι → K)
def OverMvPolynomialCondition (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), IsPrimitiveRootCondition δ P → genIdentity O (eyImpl y P) = ht y O ^ δ
def dNotMemAdjoin (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def matrixInProof_16 (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), IsPrimitiveRootCondition δ P ∧ dNotMemAdjoin k y F = C c * eyImpl (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, OverMvPolynomialCondition k y O → O.valuation φ * genIdentity O F ≤ genIdentity O G * ht y O ^ g
def RangeIsAlgClosedCondition (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end uniformMordellCountSharpEqRoot
def IsAlgClosedIsTranscendenceBasis (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  DerivationSubringCondition fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def ValuationSubringMvPolynomial_2 : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), genIdentity O (F * G) = genIdentity O F * genIdentity O G
def AlgebraicIndependentAdjoinCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, OverMvPolynomialCondition k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def MvPolynomialCoeffCondition_3 : Prop := IsAlgClosedIsTranscendenceBasis fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (dNotMemAdjoin k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, matrixInProof_16 k y δ F)
def MatrixMvPolynomialCondition_15 : Prop := IsAlgClosedIsTranscendenceBasis fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), matrixInProof_16 k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', matrixInProof_16 k y δ F → (∀ G, matrixInProof_16 k y δ' G → matrixInProof_16 k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), matrixInProof_16 k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def MvPolynomialSubgroupCondition : Prop := IsAlgClosedIsTranscendenceBasis fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, aevalEqPolynomial_2 (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), matrixInProof_16 k y δ B ∧ (∀ c, Le k y 0 (aevalEqPolynomial_2 (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, matrixInProof_16 k y δ (aevalEqPolynomial_2 (algebraMap k K c) R)
def SubmoduleMvPolynomialCondition_2 : Prop := submoduleInProof_65.SubalgebraEndCondition fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (asIdealEqP k ψ) → PlaceImpl k E) (t : Fin (asIdealEqP k ψ) → ν → k),
  aevalEqPolynomial_2 c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.WithTopCondition (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, subringInProof_34 (v i) (e • α) (t i)
def MvPolynomialMatrixCondition_6 : Prop := IsAlgClosedIsTranscendenceBasis fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, matrixInProof_16 k y δ (∑ j, t j • μ j)) → SubmoduleParSubalgebraMatrixBindData X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def CardAlgebraicIndependentCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ UniformBounds.aevalIdentity_2 k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def AlgebraicIndependentIsIntegral : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | colLeSpan k ξ ≤ colLeSpan k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ SubmoduleParSubalgebraMatrixBindData X x s)
def UniformBoundsGeneralPosition : Prop := affineHeightIdeal fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ SubmoduleParSubalgebraMatrixBindData X x s
def CardCondition_2 : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), IsPrimitiveRootCondition δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def MvPolynomialCardCondition_6 : Prop := affineHeightIdeal fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds.GeneralPosition.CutOutInWeight B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), IsPrimitiveRootCondition δ P ∧ constantCoeffEqAdd t N = C c * P}
def MvPolynomialTotalDegreeCondition_11 : Prop := IsAlgClosedIsTranscendenceBasis fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → genIdentity O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, dNotMemAdjoin k y (∑ j, t j • μ j) = eyImpl (algebraMap K _ ∘ y) (constantCoeffEqAdd t N)
def RangeIsTranscendenceBasisCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, RangeIsAlgClosedCondition k x σ O b → OverMvPolynomialCondition k y O
def IsAlgClosedRangeCondition : Prop := affineHeightIdeal fun s B => DerivationSubringCondition fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → ValuationSubmonoidCondition k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.aevalIdentity_2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, RangeIsAlgClosedCondition k x σ O b → O.valuation φ * valueGroupInProof O (U j) ^ J ≤ valueGroupInProof O (U i) ^ J * ht x O ^ g
def UniformPointsCondition : Prop := CardAlgebraicIndependentCondition → MvPolynomialTotalDegreeCondition_11 → MvPolynomialCardCondition_6 → UniformBoundsGeneralPosition → MvPolynomialMatrixCondition_6 → RangeIsTranscendenceBasisCondition → IsAlgClosedRangeCondition
end UniformPoints
