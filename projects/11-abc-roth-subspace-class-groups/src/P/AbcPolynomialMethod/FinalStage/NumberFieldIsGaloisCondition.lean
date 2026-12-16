import P.AbcPolynomialMethod.FinalStage.PermEmpty
import P.AbcPolynomialMethod.FinalStage.PrimesPadicValIntCondition

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open NumberField IsDedekindDomain

def NumberFieldIsGaloisCondition_17 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : heightOneSpectrum_3 L) (q : ℕ),
    AlgebraMapDefsCondition w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, SubgroupZpowersCondition w γ

def NumberFieldIsGaloisCondition_7 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : heightOneSpectrum_3 L) (P : heightOneSpectrum_3 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), AlgebraMapDefsCondition w q →
        SubgroupZpowersCondition w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (sInfMatrixGt P (q : F)).toNat) (σ y) = σ y

def NumberFieldIsGaloisCondition_21 : Prop :=
  PadicValRatPadicValNatTheory.NumberFieldIsGaloisCondition_25 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : heightOneSpectrum_3 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      FilterCondition ζ x g → AlgebraMapDefsCondition w q → d < q → SubgroupZpowersCondition w γ → SubmoduleCondition_5 ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = π ∧ (H a).ShiftCondition) ∧ matrixDependent ζ x g H ≠ 0 ∧
        ∑ a, (maxInProof_10 (clsInProof_2 w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ clsInProof_2 w q (Matrix.of
              fun a => g (A a)).det - clsInProof_2 w q (matrixDependent ζ x g H) -
            valuationInProof_6 ζ x w H

def NumberFieldAbsoluteValueCondition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (differentiableOnIdentity : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = 1 ∧ (H a).ShiftCondition) ∧ matrixDependent ζ x g H ≠ 0 ∧
      ∑ a, maxInProof_10 (fun y => -Real.log (differentiableOnIdentity y)) (x (A a)) -
          s * (Real.log 2 - Real.log (differentiableOnIdentity ((d.factorial : ℕ) : L)))
        ≤ -Real.log (differentiableOnIdentity (Matrix.of fun a => g (A a)).det) + Real.log (differentiableOnIdentity (matrixDependent ζ x g H))

def primesLog_2 {L : Type} [Field L] [NumberField L] (w : Nat.Primes → heightOneSpectrum_3 L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (clsInProof_2 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def NumberFieldIsGaloisCondition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → heightOneSpectrum_3 L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q) → y ≠ 0 → primesLog_2 w τ id y = 0

def NumberFieldIsGaloisCondition_8 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : heightOneSpectrum_3 L) (q : ℕ) (P : heightOneSpectrum_3 F), AlgebraMapDefsCondition w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (sInfMatrixGt P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def NumberFieldIsGaloisCondition_16 : Prop :=
  NumberFieldIsGaloisCondition_8 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → heightOneSpectrum_3 L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q) → x ≠ 0 →
      AbcStatement.ht x ≤ primesLog_2 w τ (fun v => max v 0) (σ x)

def NumberFieldIsGaloisCondition_15 : Prop :=
  NumberFieldIsGaloisCondition_8 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → heightOneSpectrum_3 L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → heightOneSpectrum_3 F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (sInfMatrixGt (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def ArithmeticSubmoduleMatrixCondition_15 : Prop :=
  NumberFieldIsGaloisCondition_17 → PadicValRatPadicValNatTheory.NumberFieldIsGaloisCondition_25 → NumberFieldIsGaloisCondition_7 → NumberFieldIsGaloisCondition_21 → NumberFieldAbsoluteValueCondition_4 →
    NumberFieldIsGaloisCondition_13 → NumberFieldIsGaloisCondition_8 → NumberFieldIsGaloisCondition_16 → NumberFieldIsGaloisCondition_15 → NumberFieldIsGaloisCondition_2

def arithmeticSubmoduleMatrix_18 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : PermEquivPermData d :=
  ⟨π, u, i, k, false⟩

def NumberFieldIsGaloisCondition_20 : Prop :=
  PadicValRatPadicValNatTheory.NumberFieldIsGaloisCondition_25 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : heightOneSpectrum_3 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → SubmoduleCondition_5 ζ x γ π →
      ζ ^ (k : ℕ) * γ ((arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x) = (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x ∧
      (AlgebraMapDefsCondition w q → d < q → SubgroupZpowersCondition w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) ≤ 1) →
        (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x ≠ 0 →
        1 / (e : ℝ) ≤ clsInProof_2 w q ((arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x))

end ExplicitBounds.SharpInequalityReduction
