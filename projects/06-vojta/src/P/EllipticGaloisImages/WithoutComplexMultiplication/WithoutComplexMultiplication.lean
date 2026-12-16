module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Points
public import P.EllipticGaloisImages.AuxiliaryFunctions.CoreMatrixZModSubringQParamData
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace LargeGaloisImage
noncomputable section

abbrev subringInProof_33 := Matrix (Fin 2) (Fin 2) ℤ
abbrev polynomialIdentity (N : ℕ) (X : subringInProof_33) : matrixZMod_2 N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (matrixZMod_2 p)

section nonunitsInProof
variable {p : ℕ} [Fact p.Prime]

def NegZeroBoxCondition (U : Sub p) (X : matrixZMod_2 p) : Prop := ∀ Y ∈ U, zMod_12 X Y = 0
def valuationStrictBound (g h : matrixZMod_2 p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def MvPolynomialSubringCondition (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, NegZeroBoxCondition U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : matrixZMod_2 p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if NegZeroBoxCondition U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure SubMatrixZModExpansionNonunitsData (i y N m₀ : ℕ) (c : Sub p → ℤ → matrixZMod_2 p → ℤ) (F : Sub p → matrixZMod_2 p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, SummableExpCondition p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zMod_12 X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : matrixZMod_2 p, g.det * h.det = 1 → ∀ m X, c (valuationStrictBound g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def valuationIdentity (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def finInf (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // NullCondition X τ₁ τ₂}, wt i y U (polynomialIdentity p X.1) X.1.det
def SubmoduleIntermediateFieldCondition (y : ℕ) (U : Sub p) (X : subringInProof_33) : Prop := polynomialIdentity p X ≠ 0 ∧ polynomialIdentity p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | NullCondition X τ₁ τ₂ ∧ SubmoduleIntermediateFieldCondition y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → subringInProof_6 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → subringInProof_6 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, SummableExpCondition p A (b k) fun e => β k e
  integerInProof : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, polynomialIdentity p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, MvPolynomialSubringCondition i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : subringInProof_6 p ≃+* subringInProof_6 p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, MvPolynomialSubringCondition i U → ∃ U', MvPolynomialSubringCondition i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  continuousPlaceEq : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, MvPolynomialSubringCondition i U →
    R (valuationStrictBound (polynomialIdentity p g.1) (polynomialIdentity p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, MvPolynomialSubringCondition i U → ∀ e e', (n : subringInProof_6 p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → subringInProof_6 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → subringInProof_6 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, MvPolynomialSubringCondition i U → ∃ μ : ℕ, valuationIdentity (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * finInf i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, MvPolynomialSubringCondition i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖modularFormDiscriminant τ₁‖ + log⁺ ‖modularFormDiscriminant τ₂‖ + log p ^ 3)
end nonunitsInProof

def DenCofCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, MvPolynomialSubringCondition i U → SubMatrixZModExpansionNonunitsData i y N m₀ c F U
def RealCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure frameInProof where
  τ : ℍ
  u : ℂ
  metricStrictBound : u ^ 6 = periodPair_5 τ

def frameInProof.c₄ (P : frameInProof) : ℂ := periodPair_6 P.τ / P.u ^ 2
def frameInProof.c₆ (P : frameInProof) : ℂ := periodPair_8 P.τ / P.u ^ 3
def frameInProof.x (P : frameInProof) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := periodPairWeierstrassP N a P.τ / P.u
def WithoutComplexMultiplicationImpl (τ : ℍ) : Prop := ∀ X, NullCondition X τ τ → ∃ k : ℤ, X = k • 1
def SubgroupCondition (X : subringInProof_33) : Prop := ∀ (k : ℤ) (Y : subringInProof_33), X = k • Y → IsUnit k
def ValuationSubmonoidCondition (σ : ℂ ≃+* ℂ) (P P' : frameInProof) (N : ℕ) (M : matrixZMod_2 N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def CondSuccCondition (O : ValuationSubring ℂ) (N : ℕ) (P P' : frameInProof) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def SubmoduleLiftCondition : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : frameInProof), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (polynomialIdentity p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ SummableExpCondition p A (fun τ => f (g • τ)) β) →
  ∀ (P : frameInProof) (s : Finset frameInProof) (m : frameInProof → ℕ) (δ : frameInProof → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, WithoutComplexMultiplicationImpl Q.τ) → Set.InjOn (fun Q : frameInProof => (Q.c₄, Q.c₆)) (insert P s : Finset frameInProof) →
  (∀ Q ∈ s, CondSuccCondition O p Q P ∧ m Q ≤ valuationIdentity f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (modularFormDiscriminant τ - modularFormDiscriminant P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (modularFormDiscriminant P.τ * (modularFormDiscriminant P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def vAddRingChar (w : HeightOneSpectrum (𝓞 L)) : ℤ := vAdd w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def affineHeightLeAdd (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def mNePolynomial (p : ℕ) (j : L) : ℝ := affineHeightLeAdd fun w => if vAdd w j < 0 ∧ vAdd w (6 * p : L) = 0 then vAddRingChar w else 0
def ValuationCondition_2 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def logDiscr_2 : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def CoreCondition (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def ComputableFactorialCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → MvPolynomialSubringCondition i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : frameInProof) (j j' : L), ι j = modularFormDiscriminant τ → ι j' = modularFormDiscriminant P.τ →
  WithoutComplexMultiplicationImpl τ → WithoutComplexMultiplicationImpl P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset frameInProof) (k : HeightOneSpectrum (𝓞 L) → frameInProof → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : frameInProof => (Q.c₄, Q.c₆)) (insert P (s w) : Finset frameInProof) ∧ ∀ Q ∈ s w,
    vAdd w (6 * p : L) = 0 ∧ 0 ≤ vAdd w j ∧ 0 ≤ vAdd w j' ∧ 1 ≤ k w Q ∧ CoreCondition ι w (k w Q) Q.c₄ P.c₄ ∧
      CoreCondition ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → CoreCondition ι w 1 (Q.x p a) (P.x p a)) →
  affineHeightLeAdd (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + finInf i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + mNePolynomial p j + mNePolynomial p j')

def ClosedConditionDimCondition_2 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : frameInProof), (∃ P' : frameInProof, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : frameInProof, WithoutComplexMultiplicationImpl P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → WithoutComplexMultiplicationImpl P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, ValuationSubmonoidCondition σ P P' N M ∧ σ (zModStdAddChar N) = zModStdAddChar N ^ M.det.val
def FrameSubringCondition : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : frameInProof) (X : subringInProof_33), WithoutComplexMultiplicationImpl P.τ → NullCondition X P.τ Q.τ →
  σ (modularFormDiscriminant P.τ) = modularFormDiscriminant P'.τ → σ (modularFormDiscriminant Q.τ) = modularFormDiscriminant Q'.τ → ∃ X', NullCondition X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (SubgroupCondition X → SubgroupCondition X') ∧ ∀ N M M', 1 < N → ValuationSubmonoidCondition σ P P' N M → ValuationSubmonoidCondition σ Q Q' N M' →
      polynomialIdentity N X' * M = M' * polynomialIdentity N X ∨ polynomialIdentity N X' * M = -(M' * polynomialIdentity N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def ArithmeticAbelianHeightsCondition_2 {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : matrixZMod_2 p) : Prop :=
  ∃ (P P' : frameInProof) (M : matrixZMod_2 p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ ValuationSubmonoidCondition σ P P' p M ∧ M * φ = c • (φ * M)
structure AddBoundPderivGtSubmoduleAndData {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZMod_2 p) : Prop where
  cm : WithoutComplexMultiplicationImpl τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → ArithmeticAbelianHeightsCondition_2 σ τ φ
def ringHomEqSupport (p : ℕ) (X : subringInProof_33) : ℕ := ordCompl[p] X.det.natAbs
def CardFilterCondition (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : subringInProof_33), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modularFormDiscriminant τ) = modularFormDiscriminant (t k)) →
  SubgroupCondition X → SubgroupCondition Y → SubgroupCondition Z → NullCondition X (t 0) (t 1) → NullCondition Y (t 1) (t 2) → NullCondition Z (t 0) (t 2) →
  Squarefree (ringHomEqSupport p X) ∧ ringHomEqSupport p Z * (ringHomEqSupport p X).gcd (ringHomEqSupport p Y) ^ 2 = ringHomEqSupport p X * ringHomEqSupport p Y

def AlgebraMapCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZMod_2 p),
  37 ≤ p → AddBoundPderivGtSubmoduleAndData ι τ φ → ∃ (τ' : ℍ) (φ' : matrixZMod_2 p), AddBoundPderivGtSubmoduleAndData ι τ' φ' ∧ φ'.det = φ.det ∧ CardFilterCondition p τ'
def SquarefreeGcdCondition : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZMod_2 p),
  37 ≤ p → AddBoundPderivGtSubmoduleAndData ι τ φ → φ.det = 0 → CardFilterCondition p τ → ∃ (τ' : ℍ) (φ' : matrixZMod_2 p) (X : subringInProof_33), AddBoundPderivGtSubmoduleAndData ι τ' φ' ∧ φ'.det = 0 ∧
    CardFilterCondition p τ' ∧ NullCondition X τ τ' ∧ X.det = p

def ConsCondition : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, vAddRingChar w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, ValuationCondition_2 w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, ValuationCondition_2 w σ ∧ σ t = t'}, (vAdd w (t' - t) : ℝ) ≤ b w) → logDiscr_2 K ≤ affineHeightLeAdd b
def SubalgebraInsertCondition_2 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, ValuationCondition_2 w σ ∧ σ ≠ 1}.Finite ∧
  affineHeightLeAdd (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, ValuationCondition_2 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then vAddRingChar w else 0) ≤ 2 * logDiscr_2 K
def NumberFieldHeightOneSpectrum_7 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ vAddRingChar w ∧ vAddRingChar w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → affineHeightLeAdd (fun w : HeightOneSpectrum (𝓞 L) => if vAdd w (l : L) = 0 then 0 else vAddRingChar w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), mNePolynomial p (f j) = mNePolynomial p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def polynomialInProof_2 : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - modularFormDiscriminant (ofComplexInProof l B τ)) =
    (z - modularFormDiscriminant τ ^ l) * (z ^ l - modularFormDiscriminant τ) + l * MvPolynomial.aeval ![modularFormDiscriminant τ, z] Ψ
def ArithmeticCardConditionCarrier : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = modularFormDiscriminant τ → (∀ φ : matrixZMod_2 p, AddBoundPderivGtSubmoduleAndData ι τ φ → φ.det ≠ 0 → p * mNePolynomial p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : subringInProof_33), ι j' = modularFormDiscriminant τ' → NullCondition X τ τ' → X.det = p → p * mNePolynomial p j ≤ finrank ℚ K * (ht j + ht j')

def mulIdentity_5 {p : ℕ} (φ : matrixZMod_2 p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def PrimeNumberFieldCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : frameInProof) (φ : matrixZMod_2 p)
  (j : K), 37 ≤ p → ι j = modularFormDiscriminant P.τ → AddBoundPderivGtSubmoduleAndData ι P.τ φ → CardFilterCondition p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ArithmeticAbelianHeightsCondition_2 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  logDiscr_2 K ≤ 10 ^ 50 * (finrank ℚ K / mulIdentity_5 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + mNePolynomial p j) + 10 * log p * (1 + mNePolynomial p j)
def mvPolynomialMatrix : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZMod_2 p)
  (j : K), 37 ≤ p → ι j = modularFormDiscriminant τ → AddBoundPderivGtSubmoduleAndData ι τ φ → CardFilterCondition p τ →
  mulIdentity_5 φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + mulIdentity_5 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + mNePolynomial p j) + 100 * logDiscr_2 K
def GenusBoxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → GaloisImages.WithoutComplexMultiplication W → (GaloisImages.ContainsSpecialLinear W p → ¬(p : ℤ) ∣ discr F → GaloisImages.Full W p) ∧
  (¬GaloisImages.ContainsSpecialLinear W p ∨ GaloisImages.ZModPointsCondition W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZMod_2 p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ AddBoundPderivGtSubmoduleAndData ι τ φ ∧ (φ.det = 0 → GaloisImages.PointsAddOrderOfCondition W p ∧ ¬GaloisImages.ZModPointsCondition W p))
def SubTranscendentalCondition : Prop := NumberFieldHeightOneSpectrum_7 → Ext → ClosedConditionDimCondition_2 → GenusBoxCondition → AlgebraMapCondition_3 → Dual → ArithmeticCardConditionCarrier → PrimeNumberFieldCondition_3 → mvPolynomialMatrix → GaloisImages.PrimeDepDepData

end
end LargeGaloisImage
