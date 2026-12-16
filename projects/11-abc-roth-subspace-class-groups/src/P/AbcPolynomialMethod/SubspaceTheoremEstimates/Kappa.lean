import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldMatrixCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa3
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic

def arithmeticRoth_37 {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := kappa9 N q t * ∑ i, c i + N * kappa8 N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure MatrixInfinitePlaceNumNumData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (infinitePlaceInProof_42 : InfinitePlace F
    → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace
        F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  hAddBound_8 : ∀ b i, modularFormCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  hAddBound_9 : ∀ ρ, modularFormCard.varLocalHeight (ε ρ) ≤ (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * J
  hMulBound_15 : modularFormCard.varLocalHeight θ ≤ 2 * kappa11 N q d t * J
  hNumBound_2 : ∀ w i b, modularFormCard.varLocalHeight (ε (num w) * ∑ j, B (infinitePlaceInProof_42 w) i j * y b j) ≤
    (2 * kappa11 N q d t + c w i + 1 / (2 * kappa13 N q d t)) * J
  hNumLeAdd : ∀ w, modularFormCard.varLocalHeight (ε (num w) * θ) ≤ (3 * kappa11 N q d t - arithmeticRoth_37 q t (c w) + 1 / (2 * kappa13 N q d
      t)) * J
  hSumBound : modularFormCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≤
    ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J
  valueNeZero_46 : (∑ ρ, ε ρ) ^ kappa13 N q d t * θ ≠ 0
  realInProof_23 : ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) -
      kappa9 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * kappa8 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)|

structure MatrixFinitePlaceNumData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset
    (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (M : ℤ) : Prop where
  hMNeZero : M ≠ 0
  hOBound_2 : Arithmetic.intLogHeight M ≤ o
  valueNeZero_17 : ∀ g, u g ≠ 0
  hSumEqPow : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  hUnivEqPow : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ arithmeticRoth_7 N q t g' = (M : 𝓞 F) ^ kappa15 N q t
  hAddBound_7 : ∀ g, modularFormCard.varLocalHeight (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  hMulBound_6 : ∀ x, modularFormCard.varLocalHeight (y' x) ≤ kappa21 N q d t * J
  hMulBound_10 : ∀ g, modularFormCard.varLocalHeight (A g) ≤ kappa21 N q d t * J
  mvPolynomialInProof_4 : kappa9 N q t * logIdeal_3 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) +
      1)) - 6 * d * N * kappa8 N q * J ≤
    ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure PMembershipSubgroupNumData (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (jjImpl
    : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  valueNeZero_11 : j₁ ≠ j₂
  valuationNeZeroIffLe : jjImpl ≤ d
  hValueNeZero_5 : M₀ ≠ 0
  hOBound : Arithmetic.intLogHeight M₀ ≤ o
  pMembership : (M₀ : 𝓞 F) * subgroupInProof_22 y j₁ = g * a
  totalDegreeEqZero_2 : (M₀ : 𝓞 F) * (subgroupInProof_22 y j₂ + (jjImpl : 𝓞 F) * subgroupInProof_22 y j₁) = g * cc
  cardMemIdeal : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  hValueNeZero_2 : g ≠ 0
  hCcNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  hAddBound_6 : modularFormCard.varLocalHeight a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hAddBound_5 : modularFormCard.varLocalHeight cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hMulBound_5 : modularFormCard.varLocalHeight g ≤ N * J
  hMulBound_7 : modularFormCard.varLocalHeight s₀ ≤ kappa21 N q d t * J
  hMulBound_8 : modularFormCard.varLocalHeight t₀ ≤ kappa21 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def NumberFieldFinrankCondition_125 (spanBoundSubmodule : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c
      w i) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (spanBoundSubmodule N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), MatrixInfinitePlaceNumNumData N q d t B infinitePlaceInProof_42 y c J
        num ε θ

def NumberFieldFinrankCondition_156 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (submoduleZMod_2 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, modularFormCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∃ (mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (M : ℤ),
      MatrixFinitePlaceNumData N q d t B T a y ((cN N q d t u : ℝ) * logDiscr_3 B) J mvPolynomialEqDet y' A M

def NumberFieldFinrankCondition_131 (countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, modularFormCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (countablePolynomial N q d t u : ℝ) * logDiscr_3 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
      1) < affineHeight ξ →
    ∃ (j₁ j₂ : Fin N) (jjImpl : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      PMembershipSubgroupNumData N q d t u y ((countablePolynomial N q d t u : ℝ) * logDiscr_3 B) J j₁ j₂ jjImpl M₀ a cc g s₀ t₀ h'

def ArithmeticRothCondition_28 : Prop :=
  ∀ (N q d t u : ℕ) (S E restrictDegreeInProof_2 submoduleCompletionLen x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N q -
        d) * J ≤ restrictDegreeInProof_2 →
    kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ submoduleCompletionLen →
    restrictDegreeInProof_2 + submoduleCompletionLen ≤ x →
    0 ≤ arithmeticRoth_5 N q d t u 0 0 ∧ arithmeticRoth_5 N q d t u 0 0 + 1 / (kappa22 N q d t u :
        ℝ) ≤ arithmeticRoth_6 N q d t u 0 * (x / J)

def ArithmeticRothCondition_25 : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) -
      1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ arithmeticRoth_5 N q d t u h' j ∧ arithmeticRoth_5 N q d t u h' j + 1 / (kappa22 N q d t u :
          ℝ) ≤ arithmeticRoth_6 N q d t u j * (x / J)

def kappa23 (spanBoundSubmodule cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (spanBoundSubmodule N q d t u + cN N q d t u + countablePolynomial N q d t u
      + 1)

def CountablePolynomialCondition : Prop :=
  ∀ spanBoundSubmodule cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_125 spanBoundSubmodule → NumberFieldFinrankCondition_156 cN → NumberFieldFinrankCondition_131 countablePolynomial → ArithmeticRothCondition_28 →
      ArithmeticRothCondition_25 →
    NumberFieldFinrankCondition_88 → NumberFieldFinrankCondition_46 (kappa23 spanBoundSubmodule cN countablePolynomial)

def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20
      N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1

def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end ExplicitBounds.SubspaceTheorem
