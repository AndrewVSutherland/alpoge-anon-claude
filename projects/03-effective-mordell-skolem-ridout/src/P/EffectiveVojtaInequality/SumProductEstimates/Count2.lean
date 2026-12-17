module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HeightTransfer

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Height
open scoped Pointwise Classical

def MatrixLogCondition : Prop := ∀ {Ω α β γ : Type} (μ : matrixInProof_18 Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.SuppCondition →
  0 ≤ μ.suppInProof X Y ∧ μ.suppInProof X Y ≤ μ.existsNeZeroInjective X ∧ μ.existsNeZeroInjective X ≤ Real.log #(μ.supp.image X) ∧
  (μ.SuppCondition_2 Z Y → μ.suppInProof X Z ≤ μ.suppInProof X Y) ∧ (μ.SuppCondition_2 Y X → μ.suppInProof X Y = 0) ∧
  μ.suppInProof (fun ω => (X ω, Z ω)) Y = μ.suppInProof Z Y + μ.suppInProof X (fun ω => (Y ω, Z ω))

def MatrixCondition_30 (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.SuppCondition → μ₂.SuppCondition →
  (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.inlMemInr μ₂).mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) W ≤ ε * (μ₁.suppInProof x al + μ₂.suppInProof y be)

def MatrixConditionCondition_27 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ MatrixCondition_30 ε κ

def MatrixExpCondition_5 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : matrixInProof_18 Ω₁)
  (μ₂ : matrixInProof_18 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.SuppCondition → μ₂.SuppCondition →
  (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.suppInProof x al + μ₂.suppInProof y be < Real.exp (-21 / ε) →
  (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) W ≤ ε * (μ₁.suppInProof x al + μ₂.suppInProof y be)

def MatrixCondition_54 : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : matrixInProof_18 Ω₁)
  (μ₂ : matrixInProof_18 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.SuppCondition → μ₂.SuppCondition →
  (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.inlMemInr μ₂).mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.suppInProof x al + μ₂.suppInProof y be)

def MatrixLamCondition_4 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.SuppCondition → μ₂.SuppCondition →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.arithmeticOrder (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.arithmeticOrder fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.arithmeticOrder (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.arithmeticOrder fun ω => mu ω = l) →
  (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.suppInProof (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.suppInProof (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.suppInProof (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.suppInProof (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.inlMemInr μ₂).mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.suppInProof_3 (fun ω => |(X ω : ℝ)|) + μ₂.suppInProof_3 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def MatrixExpCondition_4 : Prop := ∀ {Ω α β : Type} (μ : matrixInProof_18 Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.SuppCondition →
  0 < γ → μ.suppInProof T V ≤ K → γ ≤ μ.arithmeticOrder E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.arithmeticOrder fun ω => E ω ∧ T ω = τ (V ω)

def MatrixConditionCondition_22 : Prop := MatrixLogCondition → MatrixExpCondition_5
def MatrixConditionCondition_20 : Prop := MatrixLogCondition → MatrixCondition_54
def MatrixConditionCondition_28 : Prop := MatrixExpCondition_5 → MatrixCondition_54 → MatrixConditionCondition_27
def SizesCondition_5 : Prop := MatrixLogCondition → MatrixLamCondition_4
def SizesCondition_2 : Prop := MatrixLogCondition → MatrixExpCondition_4

def sizesInProof (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def NcardLogCondition_2 : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((sizesInProof X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((sizesInProof X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (sizesInProof X₂ ν₂ θ (a * c)) (sizesInProof X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def GenusBoxCondition : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof (fun ω => Quotient.mk (valuationBound_14 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def InterCondition : Prop := MatrixLogCondition → NcardLogCondition_2 → GenusBoxCondition

namespace MvPolynomialSmallAevalIsLeftData
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def rangeIdentity_5 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (setoidInProof_21 : Setoid K) : MvPolynomialSmallAevalIsLeftData K := ⟨A, n₀, ⊤, setoidInProof_21, Setoid.comap Prod.snd setoidInProof_21⟩

def SizesCondition (σ : MvPolynomialSmallAevalIsLeftData K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' → a = a'

def FilterSubmatrixCondition (σ : MvPolynomialSmallAevalIsLeftData K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.submatrixInProof C ω.1 ω.2.2 < R₀)

end MvPolynomialSmallAevalIsLeftData

def NumberFieldHeightOneSpectrum_76 : Prop := MatrixLogCondition → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : MvPolynomialSmallAevalIsLeftData K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.IsAdmissibleImpl P A C →
  ∃ L : Finset (MvPolynomialSmallAevalIsLeftData K), (∀ τ ∈ L, τ.IsAdmissibleImpl P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.IsAdmissibleCondition P A B C ε κ R₀ ∨ τ.SizesCondition P ∨ τ.FilterSubmatrixCondition B C R₀)) ∧
    (L : Set (MvPolynomialSmallAevalIsLeftData K)).PairwiseDisjoint MvPolynomialSmallAevalIsLeftData.A' ∧ L.biUnion MvPolynomialSmallAevalIsLeftData.A' = σ₀.A' ∧
    σ₀.logInProof P B C - ε * σ₀.contDiffAtIdentity P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.logInProof P B C

def CountImpl : Prop := MatrixLogCondition → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (setoidInProof_21 : Setoid K) (L : Finset (MvPolynomialSmallAevalIsLeftData K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof (fun ω => Quotient.mk setoidInProof_21 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, existsPresheafStalk P n₀ a = existsPresheafStalk P n₀ a') →
  (∀ τ ∈ L, τ.IsAdmissibleImpl P A C ∧ τ.mu ≤ setoidInProof_21 ∧ (τ.SizesCondition P ∨ τ.FilterSubmatrixCondition B C R₀)) →
  (L : Set (MvPolynomialSmallAevalIsLeftData K)).PairwiseDisjoint MvPolynomialSmallAevalIsLeftData.A' → L.biUnion MvPolynomialSmallAevalIsLeftData.A' = A →
  (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).logInProof P B C - η / 70 * (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).contDiffAtIdentity P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.logInProof P B C → False

def CountNumberFieldCondition : Prop := MatrixLogCondition → NumberFieldHeightOneSpectrum_76 → CountImpl → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (setoidInProof_21 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof (fun ω => Quotient.mk setoidInProof_21 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : MvPolynomialSmallAevalIsLeftData K, σ.mu ≤ setoidInProof_21 ∧ σ.IsAdmissibleCondition P A B C (η / 70) κ R₀

namespace MvPolynomialSmallAevalIsLeftData
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)

def heightOneSpectrum_21 : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → valuationIdentity q a = valuationIdentity q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → valuationIdentity q c = valuationIdentity q c')

def wxImpl (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def ValuationIdentityCondition_3 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.castGtNeSec B C).suppInProof_3 (fun ω => |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 σ.wxImpl).arithmeticOrder fun p => (Δ : ℤ) ≤ |valuationIdentity q p.1.2.2 - valuationIdentity q p.2.2.2|

def submatrixValuationIdentity (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 σ.wxImpl).arithmeticOrder fun p => R₀ ≤ σ.submatrixInProof C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * valuationIdentity q (p.2.2.2 / p.1.2.2 - 1))

end MvPolynomialSmallAevalIsLeftData

def NumberFieldHeightOneSpectrum_126 : Prop := MatrixLogCondition → MatrixLamCondition_4 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0) → σ.IsAdmissibleCondition P A B C ε κ R₀ →
    ∀ q ∈ σ.heightOneSpectrum_21 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁

def MatrixConditionNumberFieldCondition : Prop := MatrixLogCondition → MatrixExpCondition_4 → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → MatrixCondition_30 ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0) → σ.IsAdmissibleCondition P A B C ε κ R₀ →
    ∀ q ∈ σ.heightOneSpectrum_21 P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁ → κ₃ ≤ σ.submatrixValuationIdentity B C q Δ R₀

def NumberFieldHeightOneSpectrum_75 : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0) → σ.mu ≤ valuationBound_14 K →
  σ.IsAdmissibleCondition P A B C ε κ R₀ →
  (∀ q ∈ σ.heightOneSpectrum_21 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.submatrixValuationIdentity B C q Δ R₀) →
  HeightOneSpectrumValuationIdentity K κ₃ K₁ R₀

def MatrixConditionNumberFieldCondition_3 : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  MatrixCondition_30 ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0) → σ.mu ≤ valuationBound_14 K →
    σ.IsAdmissibleCondition P A B C ε κ R₀ → HeightOneSpectrumValuationIdentity K κ₃ K₁ R₀

def SizesCondition_4 : Prop := MatrixLogCondition → MatrixLamCondition_4 → MatrixExpCondition_4 → NumberFieldHeightOneSpectrum_126 → MatrixConditionNumberFieldCondition → NumberFieldHeightOneSpectrum_75 → MatrixConditionNumberFieldCondition_3

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → HeightOneSpectrumValuationIdentity K κ K₁ R₀

def PositivityCountCondition : Prop := MatrixLogCondition → MatrixConditionCondition_27 → MatrixLamCondition_4 → MatrixExpCondition_4 → GenusBoxCondition → CountNumberFieldCondition → NumberFieldHeightOneSpectrum_76 → CountImpl → MatrixConditionNumberFieldCondition_3 →
  Core

def NumberFieldMonicCondition_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, valuationIdentity q c = valuationIdentity q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    affineHeightImpl (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(valuationIdentity q c' : ℝ) - valuationIdentity q c| * normFinrank q) / finrank ℚ K

def NumberFieldFinrankCondition_21 : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeightImpl x ≤ H) → #U ≤ M

def CharZeroPiFinsetCondition : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => Exceptional e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def NumberFieldFinrankCondition_195 (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, valuationIdentity p s = 0 ∧ ∀ j, valuationIdentity p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (valuationIdentity p (t j - 1)) : ℝ) * normFinrank p ≤ ∑ p ∈ Q, normFinrank p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def CorollariesCondition_311 : Prop := MvPolynomialBoundedDegreeCondition → ∀ G, Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCondition_2 G → NumberFieldFinrankCondition_195 G

def SpacePtsConditionCondition_2 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeightImpl (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def CharZeroTrdegCondition_2 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', affineHeightImpl (φ x) = affineHeightImpl x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, normFinrank p) / finrank ℚ K' ≤ ∑ q ∈ S, normFinrank q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (valuationIdentity q (φ x)) : ℝ) * normFinrank q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (valuationIdentity p x) : ℝ) * normFinrank p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, valuationIdentity q (φ x) = 0) → ∀ p ∉ Q, valuationIdentity p x = 0

def NumberFieldIntermediateField_17 : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def NumberFieldFinrankCondition_356 : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T → (∀ j, affineHeightImpl (u j) ≤ T) →
    ¬ Exceptional e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤
        ∑ q ∈ S, normFinrank q + a * T + ε * ∑ j, affineHeightImpl (u j) + C₁

def SizesCondition_3 : Prop := MvPolynomialBoundedDegreeCondition → SpacePtsConditionCondition_2 → CharZeroTrdegCondition_2 → NumberFieldIntermediateField_17 → ∀ G : ℕ → ℕ, NumberFieldFinrankCondition_195 G → NumberFieldFinrankCondition_356

def NumberFieldFinrankCondition_300 : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ HeightOneSpectrumValuationIdentity K κ K₁ R₀

def ArithmeticFixedDegreeCondition : Prop := NumberFieldMonicCondition_2 → NumberFieldFinrankCondition_21 → CharZeroPiFinsetCondition → NumberFieldFinrankCondition_356 → NumberFieldFinrankCondition_300

def SumProductCondition : Prop := SumProductImpl → NumberFieldFinrankCondition_258

structure BirationalData : Prop where
  suppIdentityRefin : MatrixLogCondition
  hmonoInProof : MatrixConditionCondition_22
  sumNonneg_2 : MatrixConditionCondition_20
  sizesInProof_3 : MatrixConditionCondition_28
  sizesCondition_3 : SizesCondition_5
  sizesCondition : SizesCondition_2
  inlInrLog_2 : NcardLogCondition_2
  genusZeroLe : InterCondition
  logBound_194 : NumberFieldHeightOneSpectrum_76
  count : CountImpl
  hstartHdisj : CountNumberFieldCondition
  sizesInProof_4 : NumberFieldHeightOneSpectrum_126
  sizesInProof_5 : MatrixConditionNumberFieldCondition
  productCardPos : NumberFieldHeightOneSpectrum_75
  sizesCondition_4 : SizesCondition_4
  evalIdentityTwo : PositivityCountCondition
  hcDivNeZero : NumberFieldMonicCondition_2
  logHeightIdentity_7 : NumberFieldFinrankCondition_21
  algebraMapInjective_2 : CharZeroPiFinsetCondition
  boundedDegreeMvPolynomial_36 : CorollariesCondition_311
  minDiscr : SpacePtsConditionCondition_2
  descend : CharZeroTrdegCondition_2
  intermediateFieldAdjoin_18 : NumberFieldIntermediateField_17
  sizesCondition_2 : SizesCondition_3
  spanBGt : ArithmeticFixedDegreeCondition
  sizesInProof_2 : SumProductCondition

theorem BirationalData.sMemEval (s : BirationalData) : Core :=
  s.evalIdentityTwo s.suppIdentityRefin (s.sizesInProof_3 (s.hmonoInProof s.suppIdentityRefin) (s.sumNonneg_2 s.suppIdentityRefin))
    (s.sizesCondition_3 s.suppIdentityRefin) (s.sizesCondition s.suppIdentityRefin) (s.genusZeroLe s.suppIdentityRefin s.inlInrLog_2) s.hstartHdisj
    s.logBound_194 s.count
    (s.sizesCondition_4 s.suppIdentityRefin (s.sizesCondition_3 s.suppIdentityRefin) (s.sizesCondition s.suppIdentityRefin) s.sizesInProof_4 s.sizesInProof_5 s.productCardPos)

theorem BirationalData.spanBGtSizes (s : BirationalData) (sizes : MvPolynomialBoundedDegreeCondition) {G : ℕ → ℕ} (frame : Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCondition_2 G) :
    NumberFieldFinrankCondition_300 :=
  s.spanBGt s.hcDivNeZero s.logHeightIdentity_7 s.algebraMapInjective_2
    (s.sizesCondition_2 sizes s.minDiscr s.descend s.intermediateFieldAdjoin_18 G (s.boundedDegreeMvPolynomial_36 sizes G frame))

theorem BirationalData.qualitativeSumProduct (s : BirationalData) (sizes : MvPolynomialBoundedDegreeCondition) {G : ℕ → ℕ} (frame : Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCondition_2 G) :
    SumProductImpl ∧ NumberFieldFinrankCondition_258 := by
  have sp : SumProductImpl := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.sMemEval η hη
    obtain ⟨R₀, -, hR₀⟩ := s.spanBGtSizes sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC dirInProof_15 muInProof hAN hBN hCNImpl hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC dirInProof_15 muInProof hAN hBN hCNImpl hN h.1 h.2)
  exact ⟨sp, s.sizesInProof_2 sp⟩

end Corollaries.SumProduct
