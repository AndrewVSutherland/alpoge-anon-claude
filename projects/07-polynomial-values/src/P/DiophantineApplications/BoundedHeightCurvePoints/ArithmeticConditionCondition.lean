module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

def NatDegreeEvalCondition {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def MvPolynomialTotalDegreeCondition_16 (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ NatDegreeEvalCondition I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def zMod_33 (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def MvPolynomialAevalCondition_33 : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (zMod_33 G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def ZModTotalDegreeCondition : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), CoeffCondition_12 G r → (zMod_33 G).totalDegree ≤ r

def RingKrullDimMvPolynomialCondition : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {zMod_33 G}) ≤ 1

def EvalRingHomCondition : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), IrreducibleMapRingHomCondition G → AlgebraMapRangeCondition G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def EvalRingHomCondition_2 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), CoeffCondition_12 G r →
  ArithmeticCondition_321 G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def NcardCondition_4 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  IrreducibleMapRingHomCondition G → CoeffCondition_12 G r → (∃ e, 1 ≤ e ∧ AlgebraMapRangeCondition G e) → 1 ≤ N →
    ((evalEvalInProof G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def NcardCondition_8 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  CoeffCondition_12 G r → ArithmeticCondition_321 G r → 1 ≤ X → ((evalEvalInProof_2 G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def NcardConditionCondition_8 : Prop := ∀ V : ℕ → ℕ, MvPolynomialTotalDegreeCondition_16 V → ShiftEvalEvalCondition → CoeffConditionShiftCondition → ShiftCondition_3 →
  ShiftCondition_4 → MvPolynomialAevalCondition_33 → ZModTotalDegreeCondition → RingKrullDimMvPolynomialCondition → EvalRingHomCondition → NcardCondition_4 V

def NcardConditionCondition_11 : Prop := ∀ V : ℕ → ℕ, MvPolynomialTotalDegreeCondition_16 V → MvPolynomialAevalCondition_33 → ZModTotalDegreeCondition → RingKrullDimMvPolynomialCondition →
  EvalRingHomCondition_2 → NcardCondition_8 V

def NcardConditionCondition_12 : Prop := ∀ V : ℕ → ℕ, NcardCondition_4 V → CoeffConditionEvalEvalCondition_2

def NcardConditionCondition_10 : Prop := ∀ V : ℕ → ℕ, NcardCondition_8 V → CoeffConditionEvalEvalCondition

def ArithmeticCondition_12 : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ NatDegreeEvalCondition I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def ArithmeticConditionCondition_118 : Prop := ∀ V : ℕ → ℕ, MvPolynomialTotalDegreeCondition_16 V → ArithmeticCondition_12

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
