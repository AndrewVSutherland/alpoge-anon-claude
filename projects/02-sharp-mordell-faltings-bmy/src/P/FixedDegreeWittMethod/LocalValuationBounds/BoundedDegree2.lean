module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

structure ZModTailDistSigData (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  adjoinLeSubmodule : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def WithTopCondition (w : PrImpl L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def DifferentiableOnIccCondition (w : PrImpl L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def ZModTailDistSigData.CondSuccCondition {ι : Type} (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, DifferentiableOnIccCondition w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def BoundedDegreeImpl {ι : Type} (ρ : ι → L) (w : PrImpl L) (q B : ℕ) : Prop :=
  (∀ i, WithTopCondition w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def ZModTailDistSigData.Bd {ι : Type} (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q B : ℕ) : Prop := BoundedDegreeImpl Φ.ρ w q B
end

def matrixInProof_38 (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ intLogHeight z ≤ h

def NumberFieldOverCondition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (WithTopCondition w q N (r : L) ↔ N ≤ padicValRat q r)

def NumberFieldIsGaloisCondition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def NumberFieldOverCondition_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι → (∀ i, WithTopCondition w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def NumberFieldOverCondition_7 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, WithTopCondition w q N (aeval (Φ.ρ i) a)

def MvPolynomialTotalDegreeCondition_8 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def NumberFieldIsGaloisCondition_31 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrImpl L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ WithTopCondition w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def DepLamCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : PrImpl L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, WithTopCondition w q 0 (f j g)) → (∀ j, ∃ g, ¬ WithTopCondition w q C (f j g)) →
    ∃ g, ∀ j, ¬ WithTopCondition w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def CharZeroTrdegCondition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ WithTopCondition w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ WithTopCondition w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def NumberFieldSubgroupCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def NumberFieldIsGaloisCondition_19 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ValuationCondition_2 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, WithTopCondition w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def NumberFieldIsGaloisCondition_24 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.CondSuccCondition w i → WithTopCondition w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.CondSuccCondition w i → WithTopCondition w q N (aeval (Φ.ρ i) a))

def NumberFieldOverCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (S : Finset ℕ) (w : ℕ → PrImpl L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.Bd (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, WithTopCondition (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      matrixInProof_38 b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, WithTopCondition (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def NumberFieldStarRingEndCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZModTailDistSigData L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ matrixInProof_38 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end Arithmetic.WittVectorMethod.Loc
