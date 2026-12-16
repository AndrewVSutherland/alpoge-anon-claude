import P.ArithmeticHyperbolicity.FrameWeightBounds.FieldEqExpBound

noncomputable section

open Metric
open scoped ComplexOrder

namespace Arithmetic.Hyperbolic.Log.ConjTransposeSuccInjTheory_2

open Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory Arithmetic.Hyperbolic.Log.ConjTransposeSuccInjTheory

variable {N n : ℕ}

theorem finrankEqCons (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space C.R) (y : Space N)
    (z : ℂ) : C.finrankEqLogHeight y (finrankInProof_2 U c z) =
      Fin.cons (C.finrankEqLogHeight y (c z) 0) fun j => ∑ a, U z j a • C.finrankEqLogHeight y (c z) a.succ := by
  unfold Pair.finrankEqLogHeight
  congr 1
  funext j
  simp only [finrankInProof_2, sumIdentity_156, Fin.cons_succ]

theorem finrankInProof_13 {C : Pair N n} {T : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hdetImpl : (Matrix.of (U z)).det ≠ 0) : C.BijectiveOfRealCondition (X z) (finrankInProof_2 U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [finrankEqCons, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have hNeInProof : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [hNeInProof, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero hdetImpl hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem valueEqMatrix {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space C.R) (z : ℂ)
    (y : Space N) (ξ : Space C.P) : (fun j => ξ ⬝ᵥ sumEqRange C.value y (finrankInProof_2 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ sumEqRange C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ sumEqRange C.value y (c z a))
  simp only [finrankInProof_2, sumIdentity_156, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem closedBallLeExp (hPL : PairPtsCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ h) {T : ℝ}
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (hdetImpl : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (hSphereMembership_3 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (finrankInProof_2 U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ cardEqT (C.finrankEqLogHeight (X z) (finrankInProof_2 U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (finrankInProof_2 U c z) := fun z hz =>
    finrankInProof_13 hX hz (hdetImpl z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (finrankInProof_2 U c z) (hbasis z hz') fun ξ hξ => ?_
  have hcert : ConjTransposeContDiffTheory.matrixInProof_115 h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [ConjTransposeContDiffTheory.matrixInProof_115, hn1, Complex.ofReal_one, div_one]
  rw [valueEqMatrix, detIdentityEqDistBound, hSphereMembership_3 z hz, ← hcert, mvPolynomialEqValue_2 hPL hX hz' hξ]
  exact distBoundIdentity_3 _ _ _

end Arithmetic.Hyperbolic.Log.ConjTransposeSuccInjTheory_2
