module
public import P.AbcPolynomialMethod.AbcStatements.Prods
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure matrixInProof_18 (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace matrixInProof_18
variable {Ω Ω' α β γ : Type}

def SuppCondition (μ : matrixInProof_18 Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def arithmeticOrder (μ : matrixInProof_18 Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def suppInProof_3 (μ : matrixInProof_18 Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def existsNeZeroInjective (μ : matrixInProof_18 Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.arithmeticOrder fun ω => X ω = x)

def suppInProof (μ : matrixInProof_18 Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.existsNeZeroInjective (fun ω => (X ω, Y ω)) - μ.existsNeZeroInjective Y

def iocLeB (s : Finset Ω) : matrixInProof_18 Ω := ⟨s, fun _ => 1 / #s⟩

def inlMemInr (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') : matrixInProof_18 (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def mvPolynomialIffAeval_2 (μ : matrixInProof_18 Ω) (W : Ω → γ) : matrixInProof_18 (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.arithmeticOrder fun ω => W ω = W p.1⟩

def SuppCondition_2 (μ : matrixInProof_18 Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end matrixInProof_18

section Field
variable {K : Type} [Field K] [NumberField K]

def valuationIdentity (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def normFinrank (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def affineHeightImpl (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def existsPresheafStalk (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ valuationIdentity q (y - x)} else ∅

variable (K) in
def valuationBound_14 : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure MvPolynomialSmallAevalIsLeftData (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace MvPolynomialSmallAevalIsLeftData
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : MvPolynomialSmallAevalIsLeftData K)

def castGtNeSec : matrixInProof_18 (K × K × K) := matrixInProof_18.iocLeB (σ.A' ×ˢ B ×ˢ C)

def logInProof : ℝ :=
  (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
    (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def contDiffAtIdentity : ℝ :=
  (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
    (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
    (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def IsAdmissibleImpl : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' → σ.F.r (a, c) (a', c))

def MatrixTranslateIsSymmPhaseCases : Prop := IsAdmissibleImpl P A C τ₁ ∧ (τ₂.A' = ∅ ∨ IsAdmissibleImpl P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def eNNRealLeBall (f : MvPolynomialSmallAevalIsLeftData K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def DimSubmoduleCondition (ε : ℝ) : Prop := MatrixTranslateIsSymmPhaseCases P A C σ τ₁ τ₂ ∧
  σ.logInProof P B C - eNNRealLeBall σ τ₁ τ₂ (logInProof P B C) ≤ ε * (σ.contDiffAtIdentity P B C - eNNRealLeBall σ τ₁ τ₂ (contDiffAtIdentity P B C)) ∧
  (eNNRealLeBall σ τ₁ τ₂ (contDiffAtIdentity P B C) < σ.contDiffAtIdentity P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def submatrixInProof (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def supportLeLog (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀)

def IsAdmissibleCondition (ε κ : ℝ) (R₀ : ℕ) : Prop := IsAdmissibleImpl P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a') ∧
  (#(σ.supportLeLog B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : MvPolynomialSmallAevalIsLeftData K, ¬ DimSubmoduleCondition P A B C σ τ₁ τ₂ ε

end MvPolynomialSmallAevalIsLeftData

def HeightOneSpectrumValuationIdentity (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuationIdentity q c = valuationIdentity q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end Corollaries.SumProduct
