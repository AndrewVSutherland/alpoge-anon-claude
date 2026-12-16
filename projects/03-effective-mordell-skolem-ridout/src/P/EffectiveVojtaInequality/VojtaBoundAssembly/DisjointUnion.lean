module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.LinearIndependentContDiffCondition

@[expose] public section

noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain

section MvPolynomialNumberFieldCondition
variable {K ι : Type} [Fintype ι]

def eNNRealLeMetric (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def disjointUnionImpl (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, eNNRealLeMetric (b i) Y

def expBound (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def FilterCondition_2 (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ eNNRealLeMetric (b i) A ≤ 1

def ContDiffOnContinuousOnCondition (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → expBound b Z ≤ L * ∏ i, √(eNNRealLeMetric (b i) A)

variable [AddCommGroup K]

def WNonnegCondition (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def NumberFieldFinrankCondition_5 (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), WNonnegCondition A Z → ContDiffOnContinuousOnCondition A Z M

open Classical in
def fixCut (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  expBound b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def WNonnegCondition_2 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end MvPolynomialNumberFieldCondition

def wNonneg {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def genFinsuppMembership_2 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def valuationIdentity (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def stepBoundInProof_2 (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (valuationIdentity v (t - 1)) (valuationIdentity v (t' - 1)))

structure CountableCardCondition (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  grpOver : K →+* K
  Γ : Set K
  hGrpOverEqOne : ∀ u ∈ Γ, u * grpOver u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] CountableCardCondition.fintype

namespace CountableCardCondition
variable (X : CountableCardCondition K)

def size (u : K) : ℝ := ∑ p, (|valuationIdentity (X.val p) u| : ℤ) * X.w p

def computableGt_3 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def cardBound {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def mvPolynomialInProof_4 (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  stepBoundInProof_2 (X.val p) (u / σ) (u * X.grpOver σ) -
    if p ∉ S ∧ valuationIdentity (X.val p) σ = 0 ∧ valuationIdentity (X.val p) (X.grpOver σ) = 0 ∧
      (valuationIdentity (X.val p) u ≠ 0 ∨ stepBoundInProof_2 (X.val p) (u / σ) (u * X.grpOver σ) ≠ 0) then 1 else 0

def inlGt (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.mvPolynomialInProof_4 S σ u p * X.w p

open Classical in
def productSubmodules_3 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, valuationIdentity (X.val p) (z i) ≠ 0, X.w p

def indicatorIdentity (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def FormsNcardCondition (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.inlGt S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure UltrafilterTendstoTendstoCharZero (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : NumberFieldFinrankCondition_5 (2 * l) A M
  lower : NumberFieldFinrankCondition_5 (2 * l - 2) A M₀
  mvPolynomialLeFinrank : X.FormsNcardCondition q B

end CountableCardCondition

def DepthSizeDepthCondition (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def arithmeticSupportCard (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def normFinrank [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def valuationNormFinrank [NumberField K] (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : CountableCardCondition K where
  P := Q
  val p := p.1.valuation K
  w p := normFinrank p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  grpOver := grpOver
  Γ := {u | u * grpOver u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  hGrpOverEqOne _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def NumberFieldInfinitePlaceCondition_2 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, stepBoundInProof_2 (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ stepBoundInProof_2 (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * normFinrank p ≤ E

def leTransZeroLeOne_2 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end Corollaries.LaplacianWNonnegTheory
