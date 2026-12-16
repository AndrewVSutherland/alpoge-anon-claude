import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace Arithmetic.SubElimCondition

structure valuationSubringInProof (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  filterIff_10 : π ≠ 0
  hOrdEqOne : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace valuationSubringInProof

variable (v : valuationSubringInProof K)

def WithTopCondition (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def valuationEqOne_2 (a : K) : ℤ := max 0 (-v.ord a)

def TaylorCoeffCondition (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.WithTopCondition (n - j * l) ((taylor c h).coeff j)

def idealInclusion (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.WithTopCondition l (x - c)

def qInProof (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def edgeInProof (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.idealInclusion I p.2 p.1)).filter fun E => 2 ≤ #E.2

def PrimeCondition_16 (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.idealInclusion I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.idealInclusion I c i)

def isUnitGtElim (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.WithTopCondition 0 a → v.WithTopCondition 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.WithTopCondition 0 a

end valuationSubringInProof

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def valuationSubringInProof.F (v : valuationSubringInProof K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.edgeInProof I (-v.isUnitGtElim I) (v.isUnitGtElim I), wt c #I #E.2

inductive DerivationConstLinOrdCases : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : DerivationConstLinOrdCases 0 fun _ => a
  | lin (x : K) : DerivationConstLinOrdCases 1 fun e => e x
  | zero (n : ℕ) : DerivationConstLinOrdCases n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : DerivationConstLinOrdCases n f → DerivationConstLinOrdCases n g → DerivationConstLinOrdCases n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : DerivationConstLinOrdCases m f → DerivationConstLinOrdCases n g → DerivationConstLinOrdCases (m + n) fun e => f e * g e

def submoduleInProof_23 (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def CharZeroIntermediateFieldCondition_10 : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ submoduleInProof_23 k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def valuationSubringInProof.rangeMemNonunits (v : valuationSubringInProof K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.valuationEqOne_2 z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : valuationSubringInProof K → ℕ) (𝒱 : Set (valuationSubringInProof K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.WithTopCondition 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.WithTopCondition 0 (a i) ∧ v.WithTopCondition 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  evalEqSum : ∀ (N : ℕ) (Δ : Derivation k K K → K), DerivationConstLinOrdCases N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.rangeMemNonunits Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end Arithmetic.SubElimCondition
