import P.AbcPolynomialMethod.NumberFieldAbcTriples.ComputableCondition

noncomputable section

namespace ExplicitBounds.CurvesImpl.AdjoinRootFormTheory

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure MvPolynomialMonicMonicFormData (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def mvPolynomialInProof_447 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def mvPolynomialInProof_755 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def mvPolynomialMvPolynomial_9 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * mvPolynomialInProof_755 0 G + C (MvPolynomial.C β) * mvPolynomialInProof_755 1 G +
    C lm * derivative G

structure MvPolynomialFormLamFormData (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : MvPolynomialMonicMonicFormData a N G
  lam : lm.IsHomogeneous (a - 1)
  vanishingIdealEqIdeal : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ mvPolynomialInProof_447 G (derivative G) →
    h ∣ mvPolynomialInProof_447 G (mvPolynomialMvPolynomial_9 G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def evalReflect (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)

noncomputable def fiberSumMap (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, evalReflect (G.coeff i)

end

section

def SubgroupCoreConditionCondition_3 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    MvPolynomialFormLamFormData a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement.ht t ≤ A * (1 + fiberSumMap G + AbcStatement.ht α + AbcStatement.ht β + evalReflect lm +
      Real.log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_3 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, SubgroupCoreConditionCondition_3 a N d A

def ComputableCondition_128 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, SubgroupCoreConditionCondition_3 a N d (A (a, N, d))

theorem formMonic_2 {a N d : ℕ} {A : ℝ} (h : Arithmetic.D.NumberFieldFinrankCondition_14 a N d A) : SubgroupCoreConditionCondition_3 a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.vanishingIdealEqIdeal, hD.R⟩

theorem impFormMonic (h : Arithmetic.D.ArithmeticCondition_12) : NumberFieldFinrankCondition_3 :=
  fun a N d ↦ (h a N d).imp fun _ ↦ formMonic_2

theorem computableCondition_104 (h : Arithmetic.D.ComputableCondition_14) : ComputableCondition_128 :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ formMonic_2 (hc a N d)⟩

end

theorem corollariesInProof_12 : NumberFieldFinrankCondition_3 :=
  impFormMonic rangeInProof_3

theorem computableCondition_140 : ComputableCondition_128 :=
  computableCondition_104 computableCondition_12

end ExplicitBounds.CurvesImpl.AdjoinRootFormTheory
