import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialTotalDegreeCondition

namespace Arithmetic.AdjoinRootSupportTheory
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure SubfieldWittVectorCondition (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def finrankBound (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def natDegreeBound (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def mvPolynomialLam (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * natDegreeBound 0 G + C (MvPolynomial.C β) * natDegreeBound 1 G + C lm * derivative G
structure DataImpl (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : SubfieldWittVectorCondition a N G
  lam : lm.IsHomogeneous (a - 1)
  vanishingIdealEqIdeal : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ finrankBound G (derivative G) → h ∣ finrankBound G (mvPolynomialLam G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def hPImpl (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
noncomputable def supportCoeff_3 (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, hPImpl (G.coeff i)
end
def NumberFieldFinrankCondition_14 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), DataImpl a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement.ht t ≤ A * (1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hPImpl lm + Real.log |(discr F : ℝ)|)
def ComputableCondition_72 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, NumberFieldFinrankCondition_14 a N d A
def ComputableCondition_83 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, NumberFieldFinrankCondition_14 a N d (A (a, N, d))

theorem formMonic {a N d : ℕ} {A : ℝ} (h : Arithmetic.D.NumberFieldFinrankCondition_14 a N d A) : NumberFieldFinrankCondition_14 a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.vanishingIdealEqIdeal, hD.R⟩ s t hst

theorem computableCondition_31 (h : Arithmetic.D.ArithmeticCondition_12) : ComputableCondition_72 := fun a N d => (h a N d).imp fun _ => formMonic

theorem computableCondition_49 (h : Arithmetic.D.ComputableCondition_14) : ComputableCondition_83 := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => formMonic (hc a N d)⟩

end Arithmetic.AdjoinRootSupportTheory
