import Mathlib
import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial

abbrev subringInProof_4 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure SubfieldWittVectorCondition (a N : ℕ) (G : (subringInProof_4 F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def finrankBound (G H : (subringInProof_4 F)[X]) : subringInProof_4 F := Algebra.norm (subringInProof_4 F) (AdjoinRoot.mk G H)

def natDegreeBound (i : Fin 2) (G : (subringInProof_4 F)[X]) : (subringInProof_4 F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvPolynomialLam (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : (subringInProof_4 F)[X] :=
  C (MvPolynomial.C α) * natDegreeBound 0 G + C (MvPolynomial.C β) * natDegreeBound 1 G + C lam * derivative G

structure DataImpl (a N : ℕ) (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : SubfieldWittVectorCondition a N G
  hlam : lam.IsHomogeneous (a - 1)
  vanishingIdealEqIdeal : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : subringInProof_4 F, h ∣ finrankBound G (derivative G) → h ∣ finrankBound G (mvPolynomialLam G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def Smooth (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]
def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
def supportCoeff_3 (G : (subringInProof_4 F)[X]) : ℝ := ∑ i ∈ G.support, hP (G.coeff i)
def hU (f : F[X]) : ℝ := ∑ i ∈ f.support, AbcStatement.ht (f.coeff i)
end HyperbolicUniformPointsCondition

def NumberFieldFinrankCondition_14 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement.ht t ≤ A * (1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam + Real.log |(discr F : ℝ)|)

def ArithmeticCondition_12 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, NumberFieldFinrankCondition_14 a N d A

def ArithmeticCondition_5 (A0Impl : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, NumberFieldFinrankCondition_14 a N d (A0Impl a N d)

def ComputableCondition_14 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ ArithmeticCondition_5 A

def SpaceConsCondition (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement.ht t ≤ A * (1 + hU f + Real.log |(discr F : ℝ)|)

def SuperellipticConditionCondition_2 : Prop := ∀ N m d : ℕ, SuperellipticCondition N m → ∃ A : ℝ, SpaceConsCondition N m d A

def SuperellipticConditionCondition (A0Impl : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticCondition N m → SpaceConsCondition N m d (A0Impl N m d)

def ComputableCondition_129 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ SuperellipticConditionCondition A

def NumberFieldFinrankCondition_352 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → AbcStatement.ht (P j / P i) ≤ A * (1 + hP G + Real.log |(discr F : ℝ)|)

def ArithmeticCondition_275 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, NumberFieldFinrankCondition_352 N d A

def ArithmeticCondition_623 (A0Impl : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → NumberFieldFinrankCondition_352 N d (A0Impl N d)

def ComputableCondition_139 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ArithmeticCondition_623 A

end Arithmetic.D
