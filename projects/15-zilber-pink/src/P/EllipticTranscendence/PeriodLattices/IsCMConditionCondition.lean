import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

noncomputable section

def isCMAlgebraicClosure (m : ℕ) : Set ℂ :=
  {x | IsCMImpl x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def IsCMCondition_5 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCMImpl (x i) else ¬ IsCMImpl (x i) ∧ ∃ N : ℕ, DiscriminantCondition N (x i) (x k)

def submoduleConditionGtMvPolynomial {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def MinpolyCondition_3 : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | DiscriminantCondition N x x}.Finite

def MinpolyCondition_2 : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), DiscriminantCondition N x x → DiscriminantCondition N (σ x) (σ x)

def SubmoduleDerivativeCondition : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, DiscriminantCondition N x x → x ∈ algebraicClosure ℚ ℂ

def matrixInProof_20 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → ∀ m : ℕ, (isCMAlgebraicClosure m).Finite

def AlgebraicIndependentIsAlgebraic_3 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (intermediateFieldInProof_8 t) x → IsAlgebraic (intermediateFieldInProof_8 t) y →
          (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m → (minpoly (intermediateFieldInProof_8 t) y).natDegree ≤ m →
            ¬ IsCMImpl x → DiscriminantCondition N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (intermediateFieldInProof_8 t) x → (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m → IsCMImpl x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ DiscriminantCondition N x x

def IdealMvPolynomialCondition_44 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (intermediateFieldInProof_8 t) ℂ, FiniteDimensional (intermediateFieldInProof_8 t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ mvPolynomialAeval_3 p, (fun a => σ (x a)) ∈ mvPolynomialAeval_3 p

def SubringPullCondition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsCMAlgebraMapCondition {i, k, i', k'} p →
          {x | x ∈ mvPolynomialAeval_3 p ∧ IsCMCondition_5 x i k ∧ IsCMCondition_5 x i' k'}.Finite

def MinpolyCondition : Prop := JInvariantUnlikelyIntersections.subringMvPolynomial_4

def MvPolynomialLinearIndependent : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def IsAlgClosedIdealCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ mvPolynomialEval_8 p, MvPolynomial.eval (submoduleConditionGtMvPolynomial y) G = 0) →
        ∀ x ∈ mvPolynomialAeval_3 p, MvPolynomial.eval x G = 0

def IsCMConditionCondition_4 : Prop :=
  JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition → JInvariantUnlikelyIntersections.J.IsCMCondition_3 → JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 → MvPolynomialAlgebraicNumbers → MinpolyCondition_3 ∧ SubmoduleDerivativeCondition

def MatrixCondition_62 : Prop := MinpolyCondition_3 → IntermediateFieldFiniteDimensional_2 → matrixInProof_20

def MatrixIsCMConditionCondition : Prop :=
  matrixInProof_20 → fEqFinrank → logHeightDistinct → EvalEvalCondition → JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 → JInvariantUnlikelyIntersections.J.IsCMCondition_3 → IntermediateFieldFiniteDimensional_2 → SubmoduleDerivativeCondition → AlgebraicIndependentIsAlgebraic_3

def IsCMConditionCondition_5 : Prop :=
  MvPolynomialAlgebraicNumbers → EvalEvalCondition → JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 → JInvariantUnlikelyIntersections.J.IsCMCondition_3 → IsAlgClosedIdealCondition → AlgebraicIndependentIsAlgebraic_3 → IdealMvPolynomialCondition_44 → SubringPullCondition

def IsCMConditionCondition_3 : Prop := SubringPullCondition → JInvariantUnlikelyIntersections.J.IsCMCondition_4 → MinpolyCondition

def MinpolyCondition_4 : Prop := MvPolynomialLinearIndependent → IsAlgClosedIdealCondition_5

def GcdConditionCondition_11 : Prop :=
  SubringPullCondition → IsAlgClosedIdealCondition_5 → JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition → JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition → JInvariantUnlikelyIntersections.J.GcdCondition_4 → JInvariantUnlikelyIntersections.IsAlgClosedIdealCondition_4

def MatrixCondition_68 : Prop :=
  MinpolyCondition_3 ∧ MinpolyCondition_2 ∧ SubmoduleDerivativeCondition ∧ matrixInProof_20 ∧ AlgebraicIndependentIsAlgebraic_3 ∧ IdealMvPolynomialCondition_44 ∧ SubringPullCondition ∧ MvPolynomialLinearIndependent ∧ IsAlgClosedIdealCondition_5

def IsCMConditionCondition_6 : Prop :=
  IsAlgClosedIdealCondition → IntermediateFieldFiniteDimensional_2 → JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 → JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition → JInvariantUnlikelyIntersections.J.IsCMCondition_4 → JInvariantUnlikelyIntersections.J.IsCMCondition_3 →
    MvPolynomialAlgebraicNumbers → ModelSequenceOfBlowupsCondition_2 → PolynomialEvalEvalCondition_3 → logHeightDistinct → EvalEvalCondition → IdealMvPolynomialCondition_44 → JInvariantUnlikelyIntersections.subringMvPolynomial_4

def IsCMConditionCondition_7 : Prop :=
  IsAlgClosedIdealCondition → IntermediateFieldFiniteDimensional_2 → JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 → JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition → JInvariantUnlikelyIntersections.J.GcdCondition_4 → JInvariantUnlikelyIntersections.J.IsCMCondition_3 → JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition →
    MvPolynomialAlgebraicNumbers → ModelSequenceOfBlowupsCondition_2 → PolynomialEvalEvalCondition_3 → logHeightDistinct → EvalEvalCondition → IdealMvPolynomialCondition_44 → MvPolynomialLinearIndependent → JInvariantUnlikelyIntersections.IsAlgClosedIdealCondition_4

theorem minpolyConditionIdentity : MinpolyCondition = JInvariantUnlikelyIntersections.subringMvPolynomial_4 := rfl

theorem minpolyCondition (h : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) : MinpolyCondition_2 := fun N σ x hx => h σ N x x hx

theorem isCMCondition_2 {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsCMCondition_5 x i k) : IsCMCondition_2 x i k := by
  unfold IsCMCondition_5 at h
  unfold IsCMCondition_2
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem isCMConditionInclusion {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (hNeInProof : s(i, k) ≠ s(i', k')) :
    {x | x ∈ mvPolynomialAeval_3 p ∧ IsCMCondition_5 x i k ∧ IsCMCondition_5 x i' k'} ⊆
      {x | x ∈ mvPolynomialAeval_3 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsCMCondition_2 x i k ∧ IsCMCondition_2 x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', hNeInProof, isCMCondition_2 h1, isCMCondition_2 h2⟩

theorem minpolyMem {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ mvPolynomialEval_8 p) : submoduleConditionGtMvPolynomial y ∈ mvPolynomialAeval_3 p :=
  algebraMapMembership_19 p y hy

theorem hcomapSubmoduleMatrix_2 (h2 : IsCMConditionCondition_4) (hB : MatrixCondition_62) (hL : MatrixIsCMConditionCondition) (hC : IsCMConditionCondition_5)
    (hZImpl : IsCMConditionCondition_3) : IsCMConditionCondition_6 := by
  intro minpolyInProof_6 coeEvalRingHom hG1Impl matroidInProof_3 hcomapSubmoduleMatrix_5 hHyNPosIdentity hcomapImpl hcomapSubmoduleMatrix_4 hcomapSubmoduleMatrix_3 submoduleMatrix_21 hG0Impl hT
  have c2 := h2 matroidInProof_3 hHyNPosIdentity hG1Impl hcomapImpl
  have boundedDegreeRename_2 := hB c2.1 coeEvalRingHom
  have hAlgebraicNumbersIdentity_14 := hL boundedDegreeRename_2 (algebraicNumbers_9 matroidInProof_3 hcomapSubmoduleMatrix_4 hcomapSubmoduleMatrix_3) submoduleMatrix_21 hG0Impl hG1Impl hHyNPosIdentity coeEvalRingHom c2.2
  exact hZImpl (hC hcomapImpl hG0Impl hG1Impl hHyNPosIdentity minpolyInProof_6 hAlgebraicNumbersIdentity_14 hT) hcomapSubmoduleMatrix_5

theorem hcomapSubmoduleMatrix (h2 : IsCMConditionCondition_4) (hB : MatrixCondition_62) (hL : MatrixIsCMConditionCondition) (hC : IsCMConditionCondition_5)
    (hbasisInr : MinpolyCondition_4) (hA : GcdConditionCondition_11) : IsCMConditionCondition_7 := by
  intro minpolyInProof_6 coeEvalRingHom hG1Impl matroidInProof_3 matroidInProof_8 hHyNPosIdentity hJ2 hcomapImpl hcomapSubmoduleMatrix_4 hcomapSubmoduleMatrix_3 submoduleMatrix_21 hG0Impl hT hMaxBound_2
  have c2 := h2 matroidInProof_3 hHyNPosIdentity hG1Impl hcomapImpl
  have boundedDegreeRename_2 := hB c2.1 coeEvalRingHom
  have hAlgebraicNumbersIdentity_14 := hL boundedDegreeRename_2 (algebraicNumbers_9 matroidInProof_3 hcomapSubmoduleMatrix_4 hcomapSubmoduleMatrix_3) submoduleMatrix_21 hG0Impl hG1Impl hHyNPosIdentity coeEvalRingHom c2.2
  exact hA (hC hcomapImpl hG0Impl hG1Impl hHyNPosIdentity minpolyInProof_6 hAlgebraicNumbersIdentity_14 hT) (hbasisInr hMaxBound_2) hJ2 matroidInProof_3 matroidInProof_8

end

end JInvariantUnlikelyIntersections.C
