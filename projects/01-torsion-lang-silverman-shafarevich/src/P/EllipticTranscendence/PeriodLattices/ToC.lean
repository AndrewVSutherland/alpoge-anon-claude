import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.E

noncomputable section

def mvPolynomialAeval_28 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ mvPolynomialAeval_3 p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def toCInProof_2 {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ ValuationSubmonoidCondition N x i k ∧ ValuationSubmonoidCondition N' x i' k'}

def MvPolynomialVarsCondition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (mvPolynomialAeval_28 p F).Finite ∧ ∀ x ∈ mvPolynomialAeval_28 p F, ∃ y ∈ mvPolynomialEval_8 p, x = toC y

def MvPolynomialBindCondition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : MvPolynomialPolynomialConstBallData n, C.V = mvPolynomialAeval_3 p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def E1Impl : Prop := MvPolynomialVarsCondition ∧ MvPolynomialBindCondition

def AlgebraicNumbersCondition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), IsCMAlgebraMapCondition T p →
          ∀ C : MvPolynomialPolynomialConstBallData n, C.V = mvPolynomialAeval_3 p → ∀ P : cardCharZero n, Over P C → Indep P (C.S ∩ T)

def OverIndepCondition_2 : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : cardCharZero n, Over P C → Indep P (JInvariantUnlikelyIntersections.H.matrixInProof_121 C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCMImpl (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ DiscriminantCondition N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (toCInProof_2 C i k i' k' X).Finite ∧ ((toCInProof_2 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def E3 : Prop := OverIndepCondition_2

def ToCCondition : Prop := E1Impl → AlgebraicNumbersCondition → OverIndepCondition_2 → JInvariantUnlikelyIntersections.IsAlgClosedIdealCondition

def ToCCondition_2 : Prop := E1Impl ∧ AlgebraicNumbersCondition ∧ E3

def GcdConditionCondition_7 : Prop :=
  JInvariantUnlikelyIntersections.I.SequenceOfBlowupsCondition → JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition → JInvariantUnlikelyIntersections.J.GcdCondition_5 → JInvariantUnlikelyIntersections.J.IsCMConditionCondition → JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition → JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition → MvPolynomialVarsCondition → AlgebraicNumbersCondition

def GcdConditionCondition_8 : Prop :=
  JInvariantUnlikelyIntersections.P.ModelSpecCondition_2 → JInvariantUnlikelyIntersections.J.GcdCondition_5 → JInvariantUnlikelyIntersections.J.IsCMConditionCondition → JInvariantUnlikelyIntersections.J.IsCMConditionCondition_2 → JInvariantUnlikelyIntersections.H.IndepMatrixCondition → OverIndepCondition_2

theorem unfoldEqInProof_23 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : MvPolynomialPolynomialConstBallData n) (hC : C.V = mvPolynomialAeval_3 p)
    (i k i' k' : Fin n) (X : ℝ) : ballInProof_6 p i k i' k' X = toCInProof_2 C i k i' k' X := by
  unfold ballInProof_6 toCInProof_2
  rw [hC]

theorem hNHrSubset {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    toCInProof_2 C i k i' k' X ⊆ toCInProof_2 C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem emptyIdentity_13 {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    toCInProof_2 C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.logBound_2
  linarith

theorem toCMembership {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : MvPolynomialPolynomialConstBallData n) (hC : C.V = mvPolynomialAeval_3 p)
    (y : Fin n → K) (hy : y ∈ mvPolynomialEval_8 p) : toC y ∈ C.V := by
  rw [hC]
  exact algebraMapMembership_19 p y hy

theorem algebraMapIdentity_404 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : MvPolynomialPolynomialConstBallData n) (hC : C.V = mvPolynomialAeval_3 p)
    (y : Fin n → K) (hy : y ∈ mvPolynomialEval_8 p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (toCMembership p C hC y hy)

theorem overIndep : ToCCondition := by
  intro hE1 hE2Impl hIntegrableGtMul K fractionRingMvPolynomial_13 hIntegrable_3 iA n p hp hdim i k i' k' hNeInProof hNS ε hε
  obtain ⟨C, hCV, -, -⟩ := hE1.2 K n p hp hdim
  have overIndep_2 : ∀ P : cardCharZero n, Over P C → Indep P (JInvariantUnlikelyIntersections.H.matrixInProof_121 C.S i k i' k') :=
    fun P hP => hE2Impl K n p hp hdim {i, k, i', k'} hNS C hCV P hP
  have hValueNonneg_31 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCMImpl (C.c a) := by
    intro a ha haS hcmImpl
    obtain ⟨y, hy, hy'⟩ := hNS.1 a ha (C.c a) hcmImpl
    exact hy' (algebraMapIdentity_404 p C hCV y hy a haS)
  have naturalInProof_41 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ DiscriminantCondition N (C.c a) (C.c b) := by
    intro a ha b hb haS hbSImpl hab N hN
    obtain ⟨y, hy, hy'⟩ := hNS.2 a ha b hb N hab
    rw [algebraMapIdentity_404 p C hCV y hy a haS, algebraMapIdentity_404 p C hCV y hy b hbSImpl] at hy'
    exact hy' hN
  obtain ⟨C0, hC0Impl⟩ := hIntegrableGtMul n C i k i' k' hNeInProof overIndep_2 hValueNonneg_31 naturalInProof_41 ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [unfoldEqInProof_23 p C hCV]
  exact hC0Impl X hX

theorem existsOver : ∃ (C : MvPolynomialPolynomialConstBallData 1) (P : cardCharZero 1), Over P C :=
  ⟨JInvariantUnlikelyIntersections.I.univPolynomial, JInvariantUnlikelyIntersections.I.diffDifferentiableOnConst, JInvariantUnlikelyIntersections.I.overUnivPolynomial⟩

end

end JInvariantUnlikelyIntersections.E
