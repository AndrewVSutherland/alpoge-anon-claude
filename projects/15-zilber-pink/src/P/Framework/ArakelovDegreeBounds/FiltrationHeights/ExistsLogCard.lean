module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ComapSubmodule
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MatrixMatrix
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open ArithmeticGaussianGeometry BinaryForms

theorem logBound_25 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    lamBinEntropy n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (monotoneInProof_4 hn).trans ?_
  unfold lamBinEntropy
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem valueNonneg_2 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem clogLeExp {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    logInProof ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        logInProof (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        logInProof (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        logInProof (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => logBound_25 hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have e3Impl := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have e4 := key (j + 1 + 1) (by nlinarith)
  have hFinrankIdentity := valueNonneg_2 p
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hAlgebraMapNeZero : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hl1Impl : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc hl1Impl hAlgebraMapNeZero (by positivity)
  have univPiFinset := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) hFinrankIdentity
  simp only [logInProof, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at hFinrankIdentity univPiFinset ⊢
  push_cast at e1 e2 e3Impl e4 hc t2 univPiFinset hFinrankIdentity ⊢
  nlinarith
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev KillingFormToSubmoduleCondition (P : Nat.Primes) : Type := {E' : Data (A.res P).M k // E.ResCondition P E'}

def algebraMapIdentity (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)

theorem mulGt_36 {C : ℝ} (hC : d.LogDegCondition C) {e : ℕ} (he : e ≤ 2 * E.sumR + 1) (hR : 1 ≤ E.sumR) :
    ∃ ε, SubResPrimesWordData d (E.sections e) (fun P (E' : KillingFormToSubmoduleCondition E P) => E'.1.sections e) ε (2 * algebraMapIdentity d E C) := by
  obtain ⟨hdegImpl, δ, hValueNonneg, hTotalDegreeLeS, hδ⟩ := hC E e he hR
  refine ⟨δ, finInProof E.toData E.fin e, hValueNonneg, fun s => ?_, fun P E' => ?_⟩
  · have := hTotalDegreeLeS s
    rw [Finset.sum_neg_distrib] at hdegImpl
    unfold algebraMapIdentity
    linarith
  · have le := resBound E P E'.1 E'.2 e
    simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq, sup_eq_right.2 le, inf_eq_left.2 le, A.rank_red]
    linarith [hδ P E'.1 E'.2, hValueNonneg P]
theorem zModNeZero_3 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem dataEq {P : Nat.Primes} (E' : KillingFormToSubmoduleCondition E P) : E'.1.sumR = E.sumR := by
  simp only [BinaryForms.Data.sumR, E'.2.2.2]
def existsLogCard (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.sumR + 1) * (2 * algebraMapIdentity d E C) +
  (104 * (E.sumR + 1) ^ 2 * Real.log (2 * E.H * (E.sumR + 1)) + 2 * (E.sumR + 1) * ht p)

theorem stepGt_13 {C : ℝ} (hC : d.LogDegCondition C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.sumR) :
    ∃ ε, SubResPrimesWordData d ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j))
      (fun P (E' : KillingFormToSubmoduleCondition E P) => (E'.1.saturatedFiltration.fiber (p.1, p.2)).step (E.sumR - j)) ε (existsLogCard d E C p) := by
  have hR : 1 ≤ E.sumR := by omega
  have hH := RedDisjointEmptyLeftTheory.oneBound_4 E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := mulGt_36 d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.existsMatrixDiagonal _).evalDistinct (matrixInProof_95 (j + 1) (j + 1 + 2 * E.sumR)) le_rfl
    (matrixInProof_300 _ _)).comapSubmodule (polyMulMatrix (matrixMatrix_9 E.existsIsUnitFactorial E.R) (j + 1) (j + 1 + 2 * E.sumR))
    (one_le_pow₀ (by norm_cast; omega)) (matrixMatrixMatrix E _ _)
  have L := clogLeExp hj hH p
  rw [show atTopElim p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    stepEqSubmoduleSystem_2 E.toData E.cast (ResTrivTheory.zModNeZero_3 ℚ hp) hj]
  refine ⟨_, ((h2.evalDistinct (monomialRow p (j + 1)) hM (maxNatAbsInProof p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [existsLogCard, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have hCardLeR := dataEq E E'
    have := stepEqSubmoduleSystem_2 E'.1 E'.2.1 (ResTrivTheory.zModNeZero_3 _ hp) (hCardLeR ▸ hj)
    rw [E'.2.2.2, hCardLeR] at this
    exact this
end ResTrivTheory
end ArithmeticProofFramework
