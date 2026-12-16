module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub

theorem mulEqOne_21 {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * linearMulMatrix α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := linearMulMatrix α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, linearMulMatrix]
    · intro i j hij
      simp only [U, m, linearMulMatrix, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, linearMulMatrix]
    · intro i j hij
      simp only [L, m, linearMulMatrix, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let insertPolynomial : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixInProof_76 ℤ Fin.succ
  let MonoSubringValuationSubringData : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixInProof_76 ℤ Fin.castSucc
  have hPU : insertPolynomial * m = U := matrixEqSubmatrix _ _
  have hPL : MonoSubringValuationSubringData * m = L := matrixEqSubmatrix _ _
  refine ⟨(x • U.adjugate) * insertPolynomial + (y • L.adjugate) * MonoSubringValuationSubringData, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPU, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

theorem adjugateEqOne {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    symPowMatrix g.adjugate e * symPowMatrix g e = 1 := by
  rw [← matrixIdentity_16, Matrix.mul_adjugate, hg, one_smul, matrixEqOne_3]

theorem castRingHomEq (p : ℤ × ℤ) (e : ℕ) : intMatrixCast ℚ (monomialRow p e) = monomialRow (atTopElim p) e :=
  matrixIdentity_69 (Int.castRingHom ℚ) p e

theorem castRingHomEq_4 (α β : ℤ) (e : ℕ) : intMatrixCast ℚ (linearMulMatrix α β e) = linearMulMatrix (α : ℚ) β e :=
  matrixIdentity_130 (Int.castRingHom ℚ) α β e

theorem castRingHomEq_2 (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : intMatrixCast ℚ (symPowMatrix g e) = symPowMatrix (intMatrixCast ℚ g) e :=
  matrixIdentity_35 (Int.castRingHom ℚ) g e

theorem arithmeticActionMembership {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => arithmeticAction M.W t x i) ∈ N.1 := by
  have hx : (fun _ : Unit => arithmeticAction M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticActionEqSum]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem mulMembership_7 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem matrixMembership_9 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [arithmeticActionEqSum]⟩

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem dataCastEq (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.natDegreeNeEval v (atTopElim p) := by
  simp [SupportMonomialDataMatrixDegData.u, BinaryForms.Data.natDegreeNeEval, E.cast v, atTopElim]

theorem valueNeZero_23 (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← dataCastEq, h, Int.cast_zero])

theorem addEqEvalDistinct (hp : E.subalgebraMvPolynomial (atTopElim p)) (j : ℕ) :
    restrictedKernel (monomialRow p (j + 1)) (E.sections (j + 1)) = rationalImage (linearMulMatrix p.2 (-p.1) j) (E.sections j) := by
  have hneg : E.subalgebraMvPolynomial (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [atTopElim, Prod.ext_iff, h.1, h.2]
    · simp only [BinaryForms.Data.natDegreeNeEval, atTopElim] at h ⊢
      linear_combination -h
  have hm : intMatrixCast ℚ (linearMulMatrix p.2 (-p.1) j) = linearMulMatrix (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [castRingHomEq_4, Int.cast_neg]
  rw [restrictedKernel, rationalImage, castRingHomEq, hm, submoduleSystemSub_2 hp.1, ← BinaryForms.Data.comapSubmoduleIdentity_5 E.toData hneg j,
      comapSubmoduleEqSub, inf_comm]
  rfl

theorem evalDistinctEqStep (hp : E.subalgebraMvPolynomial (atTopElim p)) (j : ℕ) :
    rationalImage (monomialRow p (j + 1)) (E.sections (j + 1)) = (E.ringHomBound (atTopElim p)).step (E.sumR - j) := by
  have hidx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.sumR : ℝ) - j)⌉ = (E.sumR : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.sumR : ℤ) - j)
    simp only [BinaryForms.Data.sectionCoeffCountAt, hc]
    omega
  rw [BinaryForms.Data.stepEqComapDistinct E.toData hp, hidx, rationalImage, castRingHomEq]

theorem onePointInfty (hp : E.subalgebraMvPolynomial (atTopElim p)) : IsIntegerStepWithin (E.ringHomBound (atTopElim p)) E.sumR :=
  BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hp ▸ BinaryForms.Data.onePointInfty E.toData hp.1

theorem sumIdentity_3 (hp : E.subalgebraMvPolynomial (atTopElim p)) : (E.ringHomBound (atTopElim p)).firstMoment = ∑ v, (E.z v).firstMoment :=
  BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hp ▸ BinaryForms.Data.sumIdentity_3 E.toData hp.1

theorem iocEqRange_2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) = R + y.firstMoment := by
  rw [← hy.addEqRange, A.mass, mul_one, add_comm]

theorem rangeIdentity_26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j))) =
      radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2 := by
  have hl (j : ℕ) :
      FiniteMassSubmoduleSystem.rank (E.sections j) = ∑ i ∈ Finset.range j, FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - i)) := by
    rw [BinaryForms.Data.rangeIdentity_12 E.toData hp.1 j, BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hp]
  have hn := (onePointInfty E hp).powEqFinrank
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, rangeIdentity_26]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem rBound_5 {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) : |y.firstMoment| ≤ R := by
  have hs := rangeEqAdd hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => FiniteMassSubmoduleSystem.valueNonneg_5 _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem rBound_2 {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) : radius y.shiftByNegFirstMoment ≤ R := by
  have hw : y.LowStepFtopData R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass y).trans
      (hw.filterLeB (Nat.cast_nonneg R) A.mass.le)

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
