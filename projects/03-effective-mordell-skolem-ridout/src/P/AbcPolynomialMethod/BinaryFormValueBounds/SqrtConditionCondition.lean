module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

@[expose] public section

namespace Arithmetic.Roth

def arithmeticRoth_23 (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def factorialInProof_37 (n d t : ℕ) : ℕ :=
  (arithmeticRoth_23 n d t ^ 2 + 1) * (factorialInProof_27 n d t + (d + 2 * arithmeticRoth_24 d t + 2) ^ 8 + 1) + 2 * arithmeticRoth_23 n d t ^ 2 + 7

def factorialInProof_72 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := arithmeticRoth_20 (arithmeticRoth_10 (B (factorialInProof_37 n d t)) (B (factorialInProof_37 n d t)) (factorialInProof_37 n d t)) d

def logInProof_48 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * logInProof_29 (d + 2) t

def arithmeticRoth_52 (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end Arithmetic.Roth

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

abbrev ArithmeticRothCarrier (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev ArithmeticRothCarrier_2 (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev ArithmeticRothCarrier_3 (R : ℕ) : Type := Fin 2 ⊕ Fin R

def inlCastSucc (R : ℕ) (i : Fin 2) : ArithmeticRothCarrier R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def mvPolynomialInProof_121 (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : ArithmeticRothCarrier_2 R → MvPolynomial (ArithmeticRothCarrier R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (inlCastSucc R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def mvPolynomialInProof_185 (R : ℕ) : ℕ → ArithmeticRothCarrier_3 R → MvPolynomial (ArithmeticRothCarrier R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def elimInProof_48 (R μ K g t₀ : ℕ) : ℕ → ArithmeticRothCarrier_3 R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def natAbsPrimeFactors_5 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def elimInr_12 (a₀ y m : ℤ) : ℕ := y.natAbs / natAbsPrimeFactors_5 a₀ y m

def natAbsPrimeFactors_4 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ elimInr_12 a₀ y m), l ^ m.natAbs.factorization l

def subInProof_40 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def toFunPowerSeries (r v : ℕ) : ℕ := v / subInProof_40 r v

def primeFactorsFilter_2 (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (natAbsPrimeFactors_4 a₀ y m).primeFactors.filter (fun l => toFunPowerSeries r (m.natAbs.factorization l) = e),
    l ^ subInProof_40 r (m.natAbs.factorization l)

def elimElimInr (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ArithmeticRothCarrier (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, optionEquivLeftEqAeval_2 F x y, elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y), natAbsPrimeFactors_5 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y)]
    fun q => if q.2 = 0 then (primeFactorsFilter_2 r q.1 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ)
      else optionEquivLeftEqAeval_2 F x y / (primeFactorsFilter_2 r q.1 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (q.1 : ℕ)

def NullSubfieldCondition_6 (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : ArithmeticRothCarrier R → ℤ)
    (τ : ArithmeticRothCarrier R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k
      (fun j => aeval (aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_121 F R j)) τ (arithmeticRoth_18 γ₀ γ₁)
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
        elimInProof_48 R (n - 1) K (3 * h) t₀ j f) 2,
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier R => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0

def MvPolynomialLogCondition_2 (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ k * (1 + Real.log (IsOpenIsConnectedCondition F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * optionEquivLeftEqAeval_2 F x y * D →
  ∀ (lam s M : ℝ) (τ : ArithmeticRothCarrier (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    NullSubfieldCondition_6 p n k (r ^ 2 + 1) K h t₀ F (elimElimInr r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def ArithmeticRothCondition_9 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def AdmFactorialCondition_2 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, ArithmeticRothCondition_9 n d (factorialInProof_37 n d t) (arithmeticRoth_23 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      MvPolynomialLogCondition_2 n d (factorialInProof_37 n d t) (arithmeticRoth_23 n d t) K h e t₀

def ArithmeticRothCondition_23 : Prop := AdmFactorialCondition_2 RangeConditionSqrtCondition

def IsCoprimeLogCondition_5 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → optionEquivLeftEqAeval_2 F x y ≠ 0 →
    C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < heightOneSpectrumValuation (n - 1) (optionEquivLeftEqAeval_2 F x y)

def MvPolynomialCondition_18 : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → ArithmeticRothCondition_9 n d k r K h e t₀ (κ + β) β →
    MvPolynomialLogCondition_2 n d k r K h e t₀ →
    IntegerPrimeVanishingCriterion (ArithmeticRothCarrier (r ^ 2 + 1)) (ArithmeticRothCarrier_2 (r ^ 2 + 1)) (ArithmeticRothCarrier_3 (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCondition_5 n d κ β (arithmeticRoth_10 J₀ Q k) F

def MvPolynomialCondition_28 : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCondition_5 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → IsCoprimeLogCondition_2 n d κ β (arithmeticRoth_20 C d) F

def AdmCondition_3 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), AdmMvPolynomialCondition_4 adm C → AdmMvPolynomialCondition_2 adm C

def AdmCondition_2 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), AdmMvPolynomialCondition_2 adm C → AdmMvPolynomialCondition_3 adm C

def SqrtConditionRidoutWithCondition : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, AdmMvPolynomialCondition_2 SqrtCondition C → RidoutWith (logInProof_48 C)

def SqrtConditionCondition_2 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, AdmMvPolynomialCondition_4 SqrtCondition C → ArithmeticRothCondition_17 (arithmeticRoth_52 C)

def SqrtConditionLogCondition : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, AdmMvPolynomialCondition_4 SqrtCondition C → AdmMvPolynomialCondition_2 SqrtCondition C →
  MvPolynomialCondition_25 logInProof_29 (fun d t => C (logInProof_29 d t) d (arithmeticRoth_9 t)) ∧ MvPolynomialCondition_16 logInProof_29 (fun d t => C (logInProof_29 d t) d (arithmeticRoth_9 t))

def SqrtConditionCondition_4 : Prop := ∀ (n d : ℕ) (κ : ℝ), SqrtCondition n d κ → RangeConditionSqrtCondition n d κ

end Arithmetic.Roth
