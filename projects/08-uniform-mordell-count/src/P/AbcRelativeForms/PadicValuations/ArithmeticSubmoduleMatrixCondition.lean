module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame
public import P.AbcRelativeForms.PadicValuations.NumberFieldIsGaloisCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

def NumberFieldIsGaloisCondition_17 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrImpl L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, SubgroupZpowersCondition w γ

def NumberFieldIsGaloisCondition_7 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : PrImpl L)
    (P : PrImpl F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → SubgroupZpowersCondition w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (valuationIdentity P (q : F)).toNat) (σ y) = σ y

def NumberFieldIsGaloisCondition_21 : Prop :=
  BlowupSubstitution.NumberFieldIsGaloisCondition_11 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : PrImpl L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), FilterCondition ζ x g → Over w q → d < q → SubgroupZpowersCondition w γ → SubmoduleCondition_5 ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = π ∧ (H a).ShiftCondition) ∧ matrixDependent ζ x g H ≠ 0 ∧
      ∑ a, (maxInProof_10 (pMemIdeal w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ pMemIdeal w q (Matrix.of fun a => g (A a)).det - pMemIdeal w q (matrixDependent ζ x g H) - valuationInProof_6 ζ x w H

def NumberFieldAbsoluteValueCondition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (differentiableOnIdentity : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = 1 ∧ (H a).ShiftCondition) ∧ matrixDependent ζ x g H ≠ 0 ∧
      ∑ a, maxInProof_10 (fun y => -Real.log (differentiableOnIdentity y)) (x (A a)) - s * (Real.log 2 - Real.log (differentiableOnIdentity ((d.factorial : ℕ) : L)))
        ≤ -Real.log (differentiableOnIdentity (Matrix.of fun a => g (A a)).det) + Real.log (differentiableOnIdentity (matrixDependent ζ x g H))

def primesLog_2 {L : Type} [Field L] [NumberField L] (w : Nat.Primes → PrImpl L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (pMemIdeal (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def NumberFieldIsGaloisCondition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → PrImpl L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → primesLog_2 w τ id y = 0

def NumberFieldIsGaloisCondition_8 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : PrImpl L)
    (q : ℕ) (P : PrImpl F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (valuationIdentity P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def NumberFieldIsGaloisCondition_16 : Prop :=
  NumberFieldIsGaloisCondition_8 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → PrImpl L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → AbcStatement.ht x ≤ primesLog_2 w τ (fun v => max v 0) (σ x)

def NumberFieldIsGaloisCondition_15 : Prop :=
  NumberFieldIsGaloisCondition_8 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → PrImpl L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → PrImpl F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (valuationIdentity (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def ArithmeticSubmoduleMatrixCondition_15 : Prop :=
  NumberFieldIsGaloisCondition_17 → BlowupSubstitution.NumberFieldIsGaloisCondition_11 → NumberFieldIsGaloisCondition_7 → NumberFieldIsGaloisCondition_21 → NumberFieldAbsoluteValueCondition_4 → NumberFieldIsGaloisCondition_13 → NumberFieldIsGaloisCondition_8 → NumberFieldIsGaloisCondition_16 →
    NumberFieldIsGaloisCondition_15 → NumberFieldIsGaloisCondition_2

def NumberFieldValuationCondition_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (γ : L ≃ₐ[ℚ] L), ValuationCondition_2 w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def arithmeticSubmoduleMatrix_18 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : PermEquivPermData d :=
  ⟨π, u, i, k, false⟩

def EquivPermCondition_8 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x = (d.factorial : L) * arithmeticSubmoduleMatrix_2 u (x i) ∧
    ∑ k, (arithmeticSubmoduleMatrix_18 π u i k).evalLeUniv ζ x g = (d.factorial : L) • (arithmeticSubmoduleMatrix_5 u (x i) • g i)

def NumberFieldIsGaloisCondition_20 : Prop :=
  BlowupSubstitution.NumberFieldIsGaloisCondition_11 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : PrImpl L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → SubmoduleCondition_5 ζ x γ π →
    ζ ^ (k : ℕ) * γ ((arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x) = (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x ∧
    (Over w q → d < q → SubgroupZpowersCondition w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) ≤ 1) → (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x ≠ 0 →
      1 / (e : ℝ) ≤ pMemIdeal w q ((arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x))

def NumberFieldMatrixCondition_40 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def NumberFieldOverCondition_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (arithmeticSubmoduleMatrix_2 u y) ≤ 1 ∧
      maxInProof_10 (pMemIdeal w q) y = pMemIdeal w q (arithmeticSubmoduleMatrix_2 u y) - pMemIdeal w q (arithmeticSubmoduleMatrix_5 u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → pMemIdeal w q (arithmeticSubmoduleMatrix_2 u y) = 0)

def ArithmeticSubmoduleMatrixCondition_32 : Prop := NumberFieldValuationCondition_5 → EquivPermCondition_8 → NumberFieldIsGaloisCondition_20 → NumberFieldMatrixCondition_40 → NumberFieldOverCondition_8 → NumberFieldIsGaloisCondition_21

end Arithmetic.WittVectorMethod.NumberFieldSide
