import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.IdealInlCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities

open UnlikelyIntersections

noncomputable section

def setoidSmul {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X w - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p}

def pXImpl {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Ideal (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) :=
  p.comap (MvPolynomial.rename (R := JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def univSup_15 {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def evalEvalInProof_6 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def TorsionValuationSubringCondition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → ∀ v ∈ setoidSmul p, ∀ F : MvPolynomialAlgebraicNumbersCarrier n k, F ∉ p →
    ∃ (w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (G : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : MvPolynomialAlgebraicNumbersCarrier n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomialAlgebraicNumbersCarrier n k)))) ∈ p

def IdealMvPolynomialCondition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → ∀ F : MvPolynomialAlgebraicNumbersCarrier n k, F ∉ p →
    {P | P ∈ mvPolynomialAeval_5 p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ mvPolynomialAeval_5 p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def EvalEvalCondition_4 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def IsAlgebraicAffineHeightCondition_2 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → IsogenyEstimates.affineHeightImpl (u * v) ≤ IsogenyEstimates.affineHeightImpl u + IsogenyEstimates.affineHeightImpl v

def IsAlgebraicAffineHeightCondition_4 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    IsogenyEstimates.affineHeightImpl (u + v) - Real.log 2 ≤ IsogenyEstimates.affineHeightImpl u + IsogenyEstimates.affineHeightImpl v

def IsAlgebraicAffineHeightCondition_3 : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → IsogenyEstimates.affineHeightImpl (u ^ m) = |(m : ℝ)| * IsogenyEstimates.affineHeightImpl u

def IsAlgebraicPolynomialCondition : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * IsogenyEstimates.affineHeightImpl u

def PolynomialIsAlgebraicCondition_2 : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      IsogenyEstimates.affineHeightImpl α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimates.affineHeightImpl (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def PolynomialNatDegreeCondition_19 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ IsogenyEstimates.affineHeightImpl (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        IsogenyEstimates.affineHeightImpl (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def submoduleField : Prop := IsAlgebraicAffineHeightCondition_2 ∧ IsAlgebraicAffineHeightCondition_4 ∧ IsAlgebraicAffineHeightCondition_3 ∧ IsAlgebraicPolynomialCondition ∧ PolynomialIsAlgebraicCondition_2 ∧ PolynomialNatDegreeCondition_19

def PolynomialMonicCondition : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition N x y

def IsAlgebraicAffineHeightCondition : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), JInvariantUnlikelyIntersections.DiscriminantCondition N x y → IsAlgebraic ℚ x →
    IsogenyEstimates.affineHeightImpl y ≤ C * (IsogenyEstimates.affineHeightImpl x + Real.log (N : ℝ) + 1)

def H3Impl : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → IsCMInlCondition p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ algebraicNumbersMvPolynomial p, ∀ (i i' : Fin n) (N : ℕ), JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N (inlInProof_26 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ setoidSmul p ∧
        IsogenyEstimates.affineHeightImpl (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def CharZeroIsAlgClosedCondition_2 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → ∀ v ∈ setoidSmul p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ algebraicNumbersMvPolynomial p, P ∉ E → ∀ w : Fin n ⊕ Fin k, IsogenyEstimates.affineHeightImpl (P w) ≤ C * (IsogenyEstimates.affineHeightImpl (P v) + 1)

def PolynomialIsAlgebraicCondition : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → IsogenyEstimates.affineHeightImpl y ≤ (δ : ℝ) * IsogenyEstimates.affineHeightImpl φ + C

def SubmoduleFieldCondition_3 : Prop := submoduleField → PolynomialMonicCondition → IsAlgebraicAffineHeightCondition → H3Impl ∧ CharZeroIsAlgClosedCondition_2 ∧ PolynomialIsAlgebraicCondition

def coefficientNormImpl : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ IsogenyEstimates.affineHeightImpl α

def TendstoFilterCondition : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def TendstoFilterCondition_8 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) ≤ H) → a ≠ 0 → inrInProof_13 a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = univSup_15 a → b j ≠ 0) ∧
            IsogenyEstimates.affineHeightImpl (inrInProof_13 b P) ≤ (k : ℝ) * H / (Q : ℝ)

def TendstoFilterCondition_9 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) ≤ H) → a ≠ 0 → inrInProof_13 a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ inrInProof_13 c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = univSup_15 a → c j ≠ 0)

def InrLinearIndependentCondition_2 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → inrInProof_13 a P = 1 → inrInProof_13 a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ evalEvalInProof_6 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |evalEvalInProof_6 a a' l l'| ≤ |evalEvalInProof_6 a a' j j'|) ∧
          c j = evalEvalInProof_6 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = evalEvalInProof_6 a a' j j' ∧
            (∀ l, |c l| ≤ |evalEvalInProof_6 a a' j j'|) ∧ (∀ l, |c' l| ≤ |evalEvalInProof_6 a a' j j'|) ∧
              inrInProof_13 c P = 1 ∧ inrInProof_13 c' P = 1

def IntermediateFieldFiniteDimensional_15 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          inrInProof_13 a P = 1 → inrInProof_13 a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ inrInProof_13 c P = 1 ∧ inrInProof_13 c' P = 1

def CoefficientNormCondition_3 : Prop := coefficientNormImpl → TendstoFilterCondition → TendstoFilterCondition_8 → InrLinearIndependentCondition_2 → TendstoFilterCondition_9 ∧ IntermediateFieldFiniteDimensional_15

def IdealInlCondition_2 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → (∃ i : Fin n, Sum.inl i ∈ setoidSmul p) →
    (pXImpl p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) = 1

def IdealCondition_7 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsCMInlCondition p → JInvariantUnlikelyIntersections.IsCMAlgebraMapCondition_2 (pXImpl p)

def IdealInlCondition_5 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), ∀ P ∈ mvPolynomialAeval_5 p, inlInProof_26 P ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 (pXImpl p)

def IdealInlCondition_3 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → (∃ i : Fin n, Sum.inl i ∈ setoidSmul p) →
    ∀ x : Fin n → ℂ, {P | P ∈ mvPolynomialAeval_5 p ∧ inlInProof_26 P = x}.Finite

def IdealInlCondition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsCMInlCondition p → (∀ i : Fin n, Sum.inl i ∉ setoidSmul p) → inlInProof_42 p = ∅

def IdealConditionSubalgebraCondition : Prop :=
  JInvariantUnlikelyIntersections.subringMvPolynomial_4 → IdealInlCondition_2 → IdealCondition_7 → IdealInlCondition_5 → IdealInlCondition_3 → IdealInlCondition → UnlikelyIntersections.subalgebraInProof_6

def EvalEvalCondition_5 : Prop := TorsionValuationSubringCondition → IdealInlCondition_2

def EvalEvalCondition_3 : Prop := EvalEvalCondition_4 → TendstoFilterCondition_8

def CoefficientNormCondition_2 : Prop := coefficientNormImpl → TendstoFilterCondition → EvalEvalCondition_4 → InrLinearIndependentCondition_2 → TendstoFilterCondition_8 ∧ TendstoFilterCondition_9 ∧ IntermediateFieldFiniteDimensional_15

def IdealConditionSubalgebraCondition_2 : Prop := JInvariantUnlikelyIntersections.subringMvPolynomial_4 → TorsionValuationSubringCondition → IdealCondition_7 → IdealInlCondition_3 → IdealInlCondition → UnlikelyIntersections.subalgebraInProof_6

theorem hPMvPolynomial : IdealInlCondition_5 := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ pXImpl p, MvPolynomial.aeval (inlInProof_26 P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed JInvariantUnlikelyIntersections.AlgebraicNumbersImpl := inferInstance

theorem subIdentity_257 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    evalEvalInProof_6 a a' j' j = - evalEvalInProof_6 a a' j j' := by
  unfold evalEvalInProof_6; ring

theorem natAbsLeUnivSup {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ univSup_15 a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem isPrimeInProof_12 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p) : (pXImpl p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold pXImpl
  exact Ideal.comap_isPrime _ _

theorem powBoundInProof_1410 (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem evalEvalInProof_11 (h : IdealConditionSubalgebraCondition) (hc : EvalEvalCondition_5) : IdealConditionSubalgebraCondition_2 :=
  fun hZP evalEvalInProof_14 hNS hF hC => h hZP (hc evalEvalInProof_14) hNS hPMvPolynomial hF hC

theorem evalEvalInProof_10 (h : CoefficientNormCondition_3) (h3 : EvalEvalCondition_3) : CoefficientNormCondition_2 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end UnlikelyIntersections.HeightInequalities
