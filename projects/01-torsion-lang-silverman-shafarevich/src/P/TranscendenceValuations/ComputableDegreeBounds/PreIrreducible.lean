import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.TranscendenceValuations.CurvePlaces.Quantitative2

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open UniformBounds (subringInProof_4 TwoFamGenSymData MvPolynomialAevalCondition CharZeroCondition_5 FrameElimCondition_2 IsAlgClosedCharZeroCondition_5 BGtPrimePrimeSetoidData)
open SmoothHypersurfaces.EffectiveFormImpl (Val ValCondition AlgImpl LeadInlCarrier SubmonoidMatrixSubmoduleIdealData MvPolynomialSubmoduleSubgroupData arithmeticEqMvPolynomial factorialBound affineHeightIdeal)
open ValuationHeightToolkit (colLeSpan)
open UniformBoundedness.ReductionModP.J (evalInProof)
open EffectiveDefinability.subalgebraInProof_5
section uniformMordellCountSharpEqRoot
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def IsOpenIsConnectedCondition (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ LeadInlCarrier E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, arithmeticEqMvPolynomial (u j) (v j) ≠ 0 ∧ ∀ i, SubmonoidMatrixSubmoduleIdealData b τ (u j i) fun a => v j a i) ∧ MvPolynomialSubmoduleSubgroupData b (fun _ : Unit => (0 : L)) (fun j => factorialBound (arithmeticEqMvPolynomial (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def LangImpl (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ IsOpenIsConnectedCondition (E b) b m τ u f
def addSubgroupInProof (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), IsOpenIsConnectedCondition E b m τ u f ∧ ValCondition n y f ∧ ∀ i, ValCondition n y (τ i) ∧ ∀ j, ValCondition n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def mvPolynomialEqAeval (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def ArithmeticCardConditionCarrier [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ subringInProof_4 (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * evalInProof D u ^ m
def subringMvPolynomial_2 [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, AlgImpl n y (a w)) ∧ P = mvPolynomialInProof_42 a
def PbImpl (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, AlgImpl n y (a l)) ∧ (∀ o, AlgImpl n y (q o) ∧ ValCondition n (Sum.elim a η) (η' o)) ∧ (∀ o, ValCondition n (Sum.elim a η') (η o)) ∧ subringMvPolynomial_2 n y χ ∧ subringMvPolynomial_2 n y A ∧ subringMvPolynomial_2 n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', SubmonoidMatrixSubmoduleIdealData n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def filterInProof_5 (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, AlgImpl C (Sum.elim κ (η ∘ .inr)) (η o) ∧ ValCondition C (Sum.elim κ ξ) (η o)) ∧ ∀ o, ValCondition C (Sum.elim κ η) (f o)
def PostCarrier (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, subringMvPolynomial_2 n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, PbImpl n y η m (f o)) ∨
  (∃ P, subringMvPolynomial_2 n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (mvPolynomialEqAeval N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (mvPolynomialEqAeval N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ addSubgroupInProof (R n b - 1) b n (pre e n)
def intermediateFieldInProof_12 (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def ValuationSubmonoidCondition (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def AdjoinRangeCondition (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ filterInProof_5 m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ ArithmeticCardConditionCarrier k (η ∘ .inr) m (f o)
end uniformMordellCountSharpEqRoot
def CharZeroCondition_12 (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def ComputableIntermediateFieldCondition : Prop := ∀ E, Computable E → ∃ R, intermediateFieldInProof_12 E R
def ValAlgCondition : Prop := CharZeroCondition_12 fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (ValCondition b y t → ValCondition b' z t) ∧
    (AlgImpl b y t → AlgImpl b' z t) ∧ ∀ v, SubmonoidMatrixSubmoduleIdealData b y t v → ∃ v', v' ∘ s = v ∧ SubmonoidMatrixSubmoduleIdealData b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, ValCondition n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, AlgImpl n (Sum.elim y (pre e n)) t)
def SubringCharZeroCondition_3 : Prop := ∀ E, CharZeroCondition_12 fun K _ _ => CharZeroCondition_12 fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → LangImpl Ω E → LangImpl K E
def ComputableLangCondition : Prop := ∃ E, Computable E ∧ LangImpl ℚ E
def submoduleInProof_33 : Prop := ∀ E, CharZeroCondition_12 fun W _ _ => GeneralType ℚ W → LangImpl W E → Algebra.IsAlgebraic ℚ W
def AddSubgroupPreCondition : Prop := ∀ E, CharZeroCondition_12 fun Ω _ _ => CharZeroCondition_12 fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, addSubgroupInProof (E b) b n (pre (φ ∘ e) n) → ¬ LangImpl Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ LangImpl Ω E → ∃ b, ∀ᶠ n in atTop, addSubgroupInProof (E b) b n (pre (φ ∘ e) n))
def IsAlgClosedLangCondition : Prop := ∀ E, BGtPrimePrimeSetoidData fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → LangImpl Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ colLeSpan F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ colLeSpan F ξ ≤ colLeSpan F x ∧ P ∉ colLeSpan F x) → ∀ W : IntermediateField F L, GeneralType F W → W = ⊥

def IsAlgClosedMvPolynomialCondition_3 : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ colLeSpan k η, Irreducible χ → colLeSpan k η = Ideal.span {χ}) ∧ (colLeSpan k η ≠ ⊥ → ∃ χ ∈ colLeSpan k η, Irreducible χ)
def IsAlgClosedUniformBoundsCondition : Prop := FrameElimCondition_2 fun k _ _ _ _ _ _ _ u D => ∀ m f, ArithmeticCardConditionCarrier k u m f → ¬ TwoFamGenSymData D m (fun _ => 1) f
def ValuationSubringComapCondition : Prop := FrameElimCondition_2 fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ TwoFamGenSymData D m (fun _ => 1) f → ArithmeticCardConditionCarrier k u m f
def LieFinrankCondition : Prop := UniformBounds.UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → UniformBounds.LeadInlCarrier F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, ArithmeticCardConditionCarrier k u m f → ArithmeticCardConditionCarrier F (j ∘ u) m (j f)
def UniformBoundsCondition (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def AlgebraMapAlgCondition : Prop := UniformBoundsCondition fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, AlgImpl n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), subringMvPolynomial_2 n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, subringMvPolynomial_2 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def AdjoinRangeCondition_7 : Prop := UniformBoundsCondition fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  PbImpl n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → ArithmeticCardConditionCarrier k (η ∘ .inr) m f
def AdjoinRangeCondition_5 : Prop := UniformBoundsCondition fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  ArithmeticCardConditionCarrier k (η ∘ .inr) m f → ∀ᶠ n in atTop, PbImpl n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def MvPolynomialCardCondition : Prop := affineHeightIdeal fun σ C => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → ValuationSubmonoidCondition k C fun i => aeval ξ (a i) / aeval ξ b
def LinearIndependentMatrixCondition : Prop := affineHeightIdeal fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, FrameElimCondition_2 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds.aevalIdentity_2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TwoFamGenSymData D m (fun O => UniformBounds.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def SubmoduleFilterCondition : Prop := affineHeightIdeal fun σ C => σ ≤ C ∧ IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → DominatesImpl σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    AdjoinRangeCondition m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def GeneralPositionLangCondition : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), PrimrecPredEncCondition Γ E → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ n → MatrixMvPolynomialCondition Γ y → MatrixPderivGtNotAndCases Γ fun a => addSubgroupInProof (E a) (b a) (n a) (y a)
def MatrixCondition_53 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ m → PrimrecPredEncCondition Γ s → PrimrecPredEncCondition Γ r → MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ η → matrixInProof_24 Γ f →
  MatrixPderivGtNotAndCases Γ fun a => PbImpl (n a) (y a) (η a) (m a) (f a)
def PrimrecCondition_2 : Prop := ∀ (Γ : EncArrTopEncData) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ m → PrimrecPredEncCondition Γ C → PrimrecPredEncCondition Γ N → PrimrecPredEncCondition Γ s → PrimrecPredEncCondition Γ r →
  MatrixMvPolynomialCondition Γ κ → MatrixMvPolynomialCondition Γ e → MatrixMvPolynomialCondition Γ ξ → MatrixMvPolynomialCondition Γ η → MatrixMvPolynomialCondition Γ f → MatrixPderivGtNotAndCases Γ fun a => filterInProof_5 (m a) (κ a) (ξ a) (η a) (f a) → PostCarrier R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def FilterIntermediateFieldCondition (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, filterInProof_5 m κ ξ η f → P (m + C + N + s + r) fun R n => PostCarrier R n m κ e ξ η f
def IntermediateFieldCondition_2 : Prop := ∀ E R, intermediateFieldInProof_12 E R → FilterIntermediateFieldCondition fun _ O => ∃ n, O R n
def IntermediateFieldCondition : Prop := ∀ E R, intermediateFieldInProof_12 E R → affineHeightIdeal fun σ c => FilterIntermediateFieldCondition fun s O => s ≤ σ → ∃ n ≤ c, O R n
def UniformPointsCondition_5 : Prop := IntermediateFieldCondition_2 → IntermediateFieldCondition

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := affineHeightIdeal fun σ c => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → AdjoinRangeCondition m κ ξ j η f → CharZeroCondition_12 fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), MvPolynomialAevalCondition ℚ Ω → (∀ i, colLeSpan k ξ ≤ colLeSpan k (mvPolynomialEqAeval N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ colLeSpan k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (mvPolynomialEqAeval N κ (ρ ∘ e) i) P = 0
def InlIdentityUnivCondition : Prop := IntermediateFieldCondition → Core fun L _ => Nonempty (L →+* ℂ)
def CoreUniformCondition : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def HImageDisjointAckConditionCondition : Prop := SubmoduleFilterCondition → (Core fun _ _ => True) → UniformImpl
def MvPolynomialIsHomogeneousCondition_50 : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → DominatesImpl σ {x | eval x F = 0}
def IntermediateFieldGeneralType : Prop := affineHeightIdeal fun σ B => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z
def SubringCharZeroCondition : Prop := IntermediateFieldGeneralType → UniformImpl → UniformlyEncardCondition ∧ CountImpl
theorem rangeEqIdeal (existsMvPolynomialIdeal : SubmoduleFilterCondition) (qc : IntermediateFieldCondition_2) (qs : UniformPointsCondition_5) (snd : InlIdentityUnivCondition) (uniformPoints_26 : CoreUniformCondition) (top : HImageDisjointAckConditionCondition) (hysImpl : MvPolynomialIsHomogeneousCondition_50) (cmp : IntermediateFieldGeneralType) (evalEqFderiv : SubringCharZeroCondition) : QuantitativeImpl :=
  have u := top existsMvPolynomialIdeal (uniformPoints_26 (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ hysImpl k N σ δ F n l d o s)⟩, evalEqFderiv cmp u⟩
end UniformPoints
