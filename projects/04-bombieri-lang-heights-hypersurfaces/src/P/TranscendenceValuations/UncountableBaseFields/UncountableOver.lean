import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.TrdegIntermediateFields.ExplicitConstantsForm
import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck

set_option autoImplicit false
noncomputable section
namespace UniformPoints.W
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (CharZeroCondition_5 IsAlgClosedCharZeroCondition_5 DerivationSubringCondition FrameElimCondition_2 BGtPrimePrimeSetoidData subringInProof_4 IntermediateFieldCharZeroCondition BoundedByJacobianPower TwoFamGenSymData KillKillData IsTranscendenceBasisValuation IooCarrierCondition DifferentiableOnIccCondition ratFuncSubmodule subringInProof NumberFieldHeightOneSpectrum ht submoduleInProof_153)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
open scoped Classical
def submoduleInProof_53 (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section uniformMordellCountSharpEqRoot
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def TrdegOverCondition (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def subalgebraInProof (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def subfieldInProof_2 (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, DifferentiableOnIccCondition δ O F → DifferentiableOnIccCondition δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def Pa (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure MvPolynomialTotalDegreeCondition (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  aevalEqPolynomial : ∃ D, subringInProof_4 (k := k) h D ∧ ∀ i, subalgebraInProof k A (h i * D i β / β) ∧ ∀ a, subalgebraInProof k A a → subalgebraInProof k A (h i * D i a)
variable (σ) in
def submonoidEnd_2 (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ MvPolynomialTotalDegreeCondition k T A β h
def RelativeInequalityAtElimCondition (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; RangeIsAlgClosedCondition k x σ O b ∧ (SubringUnivCondition k O y ∨ range y ⊆ range x ∧ ∃ i, IsTranscendenceBasisValuation k O y i)
variable {k}
def matrixInProof_24 (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), RelativeInequalityAtElimCondition k x O b J → BoundedByJacobianPower D O m g 1) → g ∈ ratFuncSubmodule D m
end uniformMordellCountSharpEqRoot

def RangeInsertCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → TrdegOverCondition k z 1 x) ∧ (TrdegOverCondition k z c x → (c ≤ c' → TrdegOverCondition k z c' x) ∧
  (∀ i, TrdegOverCondition k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), TrdegOverCondition k x c' w → TrdegOverCondition k z (c * c') w) ∧ ((∀ i, TrdegOverCondition k z c ![x i]) → TrdegOverCondition k z (card κ * c) x ∧ TrdegOverCondition k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, TrdegOverCondition k z c ![a] → TrdegOverCondition k z c' ![b] → TrdegOverCondition k z (c + c') ![a * b] ∧ TrdegOverCondition k z (c + c') ![a / b] ∧ TrdegOverCondition k z (c + c') ![a - b] ∧ ∀ p, TrdegOverCondition k z (p * c) ![a ^ p]
def IsAlgebraicAdjoinCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, Pa k σ A O → a ∈ O) → subalgebraInProof k A a
def AddSubgroupRowCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), Pa k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → DifferentiableOnIccCondition δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def SubalgebraValuationCondition_3 : Prop := FrameElimCondition_2 fun k _ σ _ _ _ _ _ h D => ∀ T A β, MvPolynomialTotalDegreeCondition k T A β h → (∀ i, ∀ τ ∈ T, subalgebraInProof k A (h i * D i τ / τ)) ∧
  ∀ O, Pa k σ A O → (O.valuation β = 1 → SubringUnivCondition k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def AddSubgroupPreCondition : Prop := BGtPrimePrimeSetoidData fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  submonoidEnd_2 k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    submonoidEnd_2 k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def SubringCharZeroCondition : Prop := BGtPrimePrimeSetoidData fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), submonoidEnd_2 k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → subfieldInProof_2 (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → submonoidEnd_2 k (Fin n) T (algebraMap F K '' Ξ)
def GroundNumberFieldCondition_4 : Prop := CharZeroCondition_5 fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def AdjoinRangeCondition (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, TrdegOverCondition k z s ![τ]
def MvPolynomialTotalDegreeCondition_26 : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, AdjoinRangeCondition k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → subfieldInProof_2 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def IsAlgebraicSubringCondition (n s B : ℕ) : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (z : Fin n → K) θ T, AdjoinRangeCondition k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, TrdegOverCondition k z B ![ξ]) ∧ submonoidEnd_2 k (Fin n) (T : Set K) Ξ
def SubmoduleCondition_28 : Prop := ∀ n s B, IsAlgebraicSubringCondition n ((s + 2) ^ (s + 2) ^ 9) B → IsAlgebraicSubringCondition (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def SubmoduleCondition_20 : Prop := submoduleInProof_53 1 fun s B => ∀ n, IsAlgebraicSubringCondition n s B

def SubmoduleCardCondition_14 : Prop := submoduleInProof_53 1 fun s C => FinrankConditionDimCondition fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, VoImpl D s l x u → ValuationSubmonoidCondition k C x
def NumberFieldSubmoduleCondition : Prop := FinrankConditionDimCondition fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → ValuationSubmonoidCondition k s x → range y ⊆ range x → {O | IsTranscendenceBasisValuation k O y i}.encard ≤ s ∧ ∀ O π, IsTranscendenceBasisValuation k O y i → IooCarrierCondition O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * evalInProof D u) ≤ O.valuation (evalInProof D y)
def EncArrCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, IsTranscendenceBasisValuation k O v i → IooCarrierCondition O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (evalInProof D h) ≤ O.valuation (evalInProof D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), IsTranscendenceBasisValuation k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def RangeSubmonoidEndCondition : Prop := FinrankConditionDimCondition fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → ValuationSubmonoidCondition k s ξ → submonoidEnd_2 k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, IsTranscendenceBasisValuation k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ SubringUnivCondition k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → BoundedByJacobianPower D O m g 1) → g ∈ ratFuncSubmodule D m
def SubmoduleCardCondition_11 : Prop := submoduleInProof_53 1 fun s C => FinrankConditionDimCondition fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → ValuationSubmonoidCondition k s ξ → submonoidEnd_2 k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ TrdegOverCondition k ξ C x ∧ matrixInProof_24 D x

def MvPolynomialCardCondition : Prop := submoduleInProof_53 1 fun σ C => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → ValuationSubmonoidCondition k C fun i => aeval ξ (a i) / aeval ξ b
def LinearIndependentMatrixCondition : Prop := submoduleInProof_53 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, FrameElimCondition_2 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds.aevalIdentity_2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TwoFamGenSymData D m (fun O => UniformBounds.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def IntermediateFieldGeneralType : Prop := submoduleInProof_53 2 fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z
def UniformBoundsGeneralPosition : Prop := submoduleInProof_53 3 fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ SubmoduleParSubalgebraMatrixBindData X x s
def MvPolynomialCardCondition_6 : Prop := submoduleInProof_53 1 fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds.GeneralPosition.CutOutInWeight B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), IsPrimitiveRootCondition δ P ∧ constantCoeffEqAdd t N = C c * P}
def IsAlgClosedRangeCondition : Prop := submoduleInProof_53 4 fun s B => DerivationSubringCondition fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → ValuationSubmonoidCondition k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.aevalIdentity_2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, RangeIsAlgClosedCondition k x σ O b → O.valuation φ * valueGroupInProof O (U j) ^ J ≤ valueGroupInProof O (U i) ^ J * ht x O ^ g
def BinaryPolynomialTopCondition : Prop := submoduleInProof_53 1 fun s a => FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), VoImpl D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ ratFuncSubmodule D (l * j), ∀ t' ∈ ratFuncSubmodule D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def IsTranscendenceBasisSubringCondition (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → matrixInProof_24 D x → ValuationSubmonoidCondition k s x → VoImpl D s l x u → ValuationSubringRelativeInequality D s x →
    p k K σ D M x l
def CardValuationCondition : Prop := submoduleInProof_53 2 fun s e => IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, RelativeInequalityAtElimCondition k x O b J → IooCarrierCondition O π → singleIdentityLeD D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((SubringUnivCondition k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, TwoFamGenSymData D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * evalInProof D u ^ (m + 2 * e)) ≤ O.valuation g
def IsAlgClosedAlgCondition : Prop := submoduleInProof_53 2 fun s B => IsTranscendenceBasisSubringCondition s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.aevalIdentity_2 k U = submoduleInProof_153 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.aevalIdentity_2 k x ^ B
def CharZeroIsAlgClosedCondition : Prop := ∀ s, IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, RelativeInequalityAtElimCondition k x O b J → IooCarrierCondition O π → singleIdentityLeD D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def SubringPullCondition : Prop := submoduleInProof_53 5 fun s B => IsTranscendenceBasisSubringCondition s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def CardConditionCondition_5 : Prop := submoduleInProof_53 6 fun s B => HsImpl s B True ℂ
def NumberFieldSubalgebraCondition_3 : Prop := submoduleInProof_53 7 fun s B => ∀ (k : Type) [Field k] [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → HsImpl s B False k
def ComputableGeneralTypeCondition : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, MvPolynomialIsHomogeneousCondition d m) → FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → GeneralType k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (ratFuncSubmodule D w) → ∃ l > 0, l ≤ C n m * μ ∧ subringInProof k K l
def ComputableTrdegCondition : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, MvPolynomialIsHomogeneousCondition d m) → 0 < f n m ∧ MvPolynomialIsHomogeneousCondition n (f n m)
def HImageDisjointAckConditionCondition : Prop := ComputableTrdegCondition → ExplicitConstantsFormImpl
end UniformPoints.W
