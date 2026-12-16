module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound2
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem valueNonneg_22 (m : ℕ) : 0 ≤ lamBinEntropy m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [lamBinEntropy]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem monotoneInProof_4 : Monotone lamBinEntropy := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [lamBinEntropy] using valueNonneg_22 b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem valuePos_34 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < denMatrix t := MatrixDegreeCalculus.valuePos_34 t
theorem matrixEqDenMatrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    intMatrixCast ℚ (matrixInProof_195 t) = (denMatrix t : ℚ) • t := MatrixDegreeCalculus.matrixEqDenMatrix t

namespace ArakelovDegree
open ArithmeticGaussianGeometry MatrixDegreeCalculus
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem degEqZero : d.deg (⊥ : A.M.Sub ι) = 0 := MatrixDegreeCalculus.degEqZero d
theorem degEqZero_2 : d.deg (⊤ : A.M.Sub ι) = 0 := MatrixDegreeCalculus.degEqZero_2 d
theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : d.deg (BinaryForms.piSubspace U) = ∑ j, d.deg (U j) :=
  MatrixDegreeCalculus.degIdentity_3 d h
theorem subEqDeg {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    d.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := MatrixDegreeCalculus.subEqDeg d J S h

private theorem denMatrixNeZero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (denMatrix t : ℚ) ≠ 0 := by
  exact_mod_cast (MatrixDegreeCalculus.valuePos_34 t).ne'
private theorem denMatrixNeZero_2 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (denMatrix t : ℤ) ≠ 0 := by
  exact_mod_cast (MatrixDegreeCalculus.valuePos_34 t).ne'

private theorem matrixEqDenMatrix_2 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : intMatrixCast ℚ (matrixInProof_195 s * matrixInProof_195 t) = ((denMatrix s * denMatrix t : ℤ) : ℚ) • (s * t) := by
  rw [MatrixDegreeCalculus.castIdentity_3, MatrixDegreeCalculus.matrixEqDenMatrix, MatrixDegreeCalculus.matrixEqDenMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem integralIdentityIdentity_26 (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : intMatrixCast ℚ t' = (q : ℚ) • t) :
    d.rationalMapDegreeDefect S t = d.integralMapDegreeDefect S t' - FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • matrixInProof_195 t = (denMatrix t : ℤ) • t' := MatrixDegreeCalculus.injectiveMatrix_11 <| by
    rw [MatrixDegreeCalculus.matrixIdentity_148, MatrixDegreeCalculus.matrixIdentity_148, MatrixDegreeCalculus.matrixEqDenMatrix, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.integralMapDegreeDefect S) key
  rw [MatrixDegreeCalculus.integralIdentityIdentity_3 d hS hq, MatrixDegreeCalculus.integralIdentityIdentity_3 d hS (denMatrixNeZero_2 t), MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t),
    MatrixDegreeCalculus.supportMonomialEqStep (by exact_mod_cast hq) h] at v
  rw [show Real.log |((denMatrix t : ℤ) : ℝ)| = Real.log (denMatrix t) by simp] at v
  unfold rationalMapDegreeDefect
  linarith
theorem integralIdentityIdentity_4 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) : d.rationalMapDegreeDefect S (intMatrixCast ℚ t) = d.integralMapDegreeDefect S t := by
  rw [d.integralIdentityIdentity_26 hS one_ne_zero (t' := t) (by simp)]
  simp
theorem addIdentity_31 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rationalMapDegreeDefect S (q • t) = d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := MatrixDegreeCalculus.finitePlaceEqAlgebraMap t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : intMatrixCast ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [MatrixDegreeCalculus.matrixIdentity_148, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.integralIdentityIdentity_26 hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.integralIdentityIdentity_26 hS hr hu, MatrixDegreeCalculus.integralIdentityIdentity_3 d hS hn,
    MatrixDegreeCalculus.supportMonomialEqStep (by exact_mod_cast hr) hu, SubmoduleSystem.Sub.smulMemMapSmulEq (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem matrixEqZero_11 [DecidableEq ι] (hS : A.IsStepGenerated S) : d.rationalMapDegreeDefect S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← MatrixDegreeCalculus.oneIdentity_8, d.integralIdentityIdentity_4 hS, MatrixDegreeCalculus.integralIdentityEqDeg d (s := 1) (Matrix.one_mul _)]
  simp only [ArithmeticGaussianGeometry.rationalImage, MatrixDegreeCalculus.oneIdentity_8, SubmoduleSystem.Sub.matrixEqS, sub_self]
theorem valueEqZero_62 (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rationalMapDegreeDefect S t = 0 := by
  unfold rationalMapDegreeDefect
  rw [h, FiniteMassSubmoduleSystem.rank_bot, MatrixDegreeCalculus.integralIdentityEqZero_3 d (by rw [MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t)]; exact h)]; simp
theorem huSubmoduleSystemEq (hS : A.IsStepGenerated S) {t t' : Matrix κ ι ℚ} (h : S ≤ SubmoduleSystem.Sub.comap (t - t') ⊥) :
    d.rationalMapDegreeDefect S t = d.rationalMapDegreeDefect S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixDegreeCalculus.qNeMatrix t t'
  rw [d.integralIdentityIdentity_26 hS hq hu, d.integralIdentityIdentity_26 hS hq hu', MatrixDegreeCalculus.coeInjectiveImageCongrEq h, MatrixDegreeCalculus.integralIdentityIdentity_7 d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Ne.isUnit (by exact_mod_cast hq))]
theorem matrixEqAdd_5 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromBlocks t 0 0 t') = d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixDegreeCalculus.qNeMatrix t t'
  have hb : intMatrixCast ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [MatrixDegreeCalculus.matrixIdentity_140, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.integralIdentityIdentity_26 (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules hS hS') hq hb, d.integralIdentityIdentity_26 hS hq hu, d.integralIdentityIdentity_26 hS' hq hu',
    MatrixDegreeCalculus.integralIdentityIdentity_14 d hS hS', ArithmeticGaussianGeometry.directSumSubspace, SubmoduleSystem.Sub.directSumSubmodulesIdentity_6, FiniteMassSubmoduleSystem.rank_directSum]
  ring
theorem submatrixIdentity_6 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsStepGenerated S)
    (t : Matrix κ ι ℚ) : d.rationalMapDegreeDefect (reindexSubspace e S) (t.submatrix f.symm e.symm) = d.rationalMapDegreeDefect S t := by
  obtain ⟨q, u, hq, hu⟩ := MatrixDegreeCalculus.finitePlaceEqAlgebraMap t
  have hp : intMatrixCast ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.integralIdentityIdentity_26 (ArithmeticGaussianGeometry.subInProof_16 _ hS) hq hp, d.integralIdentityIdentity_26 hS hq hu, MatrixDegreeCalculus.integralIdentityIdentity_23 d e f hS, MatrixDegreeCalculus.submatrixIdentity_11,
    MatrixDegreeCalculus.subMatrixEq_3]
theorem actIdentity_9 (g : renamingGroup MixedAlphabetIndex) (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect ((A.act.hom g).app ι S) t = d.rationalMapDegreeDefect S t := by
  have h2 := MatrixDegreeCalculus.integralIdentityIdentity_20 d g hS ((2 : ℤ) • matrixInProof_195 t)
  rw [MatrixDegreeCalculus.integralIdentityIdentity_3 d (ArithmeticGaussianGeometry.actApp g hS) two_ne_zero, MatrixDegreeCalculus.integralIdentityIdentity_3 d hS two_ne_zero, MatrixDegreeCalculus.integralIdentityIdentity_20 d g hS,
    MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t), MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold rationalMapDegreeDefect
  rw [MatrixDegreeCalculus.integralIdentityIdentity_20 d g hS, e]
theorem mulEqLog [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rationalMapDegreeDefect S (p * t) = d.rationalMapDegreeDefect S t + Real.log |(p.det : ℝ)| := by
  have hc := matrixEqDenMatrix_2 p t
  have hdetImpl : ((matrixInProof_195 p).det : ℚ) = (denMatrix p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (MatrixDegreeCalculus.matrixEqDenMatrix p)
  have hP : (matrixInProof_195 p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hdetImpl
    exact (mul_ne_zero (pow_ne_zero _ (denMatrixNeZero p)) hp) hdetImpl.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SubmoduleSystem.Sub.hIdentity, ht]
    exact SubmoduleSystem.Sub.subEqTop_5 (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.integralIdentityIdentity_26 hS (mul_ne_zero (denMatrixNeZero_2 p) (denMatrixNeZero_2 t)) hc,
    MatrixDegreeCalculus.integralIdentityIdentity_19 d hS (by rw [MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t)]; exact ht) hP,
    d.integralIdentityIdentity_26 hS (denMatrixNeZero_2 t) (MatrixDegreeCalculus.matrixEqDenMatrix t), htop, ht, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, ← Rat.cast_intCast, hdetImpl]
  have hEImpl : (denMatrix p : ℝ) ≠ 0 := by exact_mod_cast denMatrixNeZero p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul hEImpl (by exact_mod_cast denMatrixNeZero t),
    Real.log_mul (pow_ne_zero _ hEImpl) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem submoduleSystemEqSub_2 (hS : A.IsStepGenerated S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect S (s * t) + d.rationalMapDegreeDefect (S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥) t = d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect (S.map t : A.M.Sub κ) s := by
  have hc := matrixEqDenMatrix_2 s t
  have hWittVectorGt := mul_ne_zero (denMatrixNeZero_2 s) (denMatrixNeZero_2 t)
  have v := MatrixDegreeCalculus.integralIdentityEqDet d hS (matrixInProof_195 s) (matrixInProof_195 t)
  rw [MatrixDegreeCalculus.idealEqRingHom (by exact_mod_cast hWittVectorGt) hc S, MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t)] at v
  rw [d.integralIdentityIdentity_26 hS hWittVectorGt hc, d.integralIdentityIdentity_26 (ArithmeticGaussianGeometry.submoduleSystemInf hS (ArithmeticGaussianGeometry.comapSubmoduleSub _ ArithmeticGaussianGeometry.subInProof_21)) (denMatrixNeZero_2 t)
    (MatrixDegreeCalculus.matrixEqDenMatrix t), d.integralIdentityIdentity_26 hS (denMatrixNeZero_2 t) (MatrixDegreeCalculus.matrixEqDenMatrix t),
    d.integralIdentityIdentity_26 (ArithmeticGaussianGeometry.subInProof_16 _ hS) (denMatrixNeZero_2 s) (MatrixDegreeCalculus.matrixEqDenMatrix s)]
  have hl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker s (S.map t : A.M.Sub κ)
  rw [SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV] at hl
  rw [← SubmoduleSystem.Sub.hIdentity]
  rw [← SubmoduleSystem.Sub.hIdentity] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast denMatrixNeZero s) (by exact_mod_cast denMatrixNeZero t)]
  linear_combination v + Real.log (denMatrix t) * hl
theorem matrixEqSubmoduleSystem [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t t') = d.rationalMapDegreeDefect S t -
      d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixDegreeCalculus.qNeMatrix t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : intMatrixCast ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [MatrixDegreeCalculus.matrixIdentity_118, hu, hu']
    ext i j
    cases j <;> simp
  have hWO := ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules hS hS'
  have v := MatrixDegreeCalculus.integralIdentityIdentity_22 d hS hS' (t := u) (t' := u')
    (by rw [MatrixDegreeCalculus.supportMonomialEqStep hq' hu, MatrixDegreeCalculus.supportMonomialEqStep hq' hu']; exact h)
  rw [MatrixDegreeCalculus.idealEqRingHom hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = intMatrixCast ℚ (Matrix.fromCols 0 1) by
      rw [MatrixDegreeCalculus.matrixIdentity_118, MatrixDegreeCalculus.matrixEqZero_27, MatrixDegreeCalculus.oneIdentity_8],
    d.integralIdentityIdentity_4 (ArithmeticGaussianGeometry.submoduleSystemInf hWO (ArithmeticGaussianGeometry.comapSubmoduleSub _ ArithmeticGaussianGeometry.subInProof_21)), d.integralIdentityIdentity_26 hWO hq hc,
    d.integralIdentityIdentity_26 hS hq hu, v, ArithmeticGaussianGeometry.directSumSubspace, SubmoduleSystem.Sub.directSumSubmodulesIdentity, sup_eq_left.2 h]
  ring

theorem logCardLe (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : StepLogCondition_2 t N) :
    d.rationalMapDegreeDefect S t ≤ FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log N + 2 * lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.valueEqZero_62 hS h0, h0, FiniteMassSubmoduleSystem.rank_bot, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (valueNonneg_22 _)
  have hD : (0 : ℝ) < denMatrix t := by exact_mod_cast MatrixDegreeCalculus.valuePos_34 t
  have hNormLeX : ∀ k i, ((matrixInProof_195 t k i).natAbs : ℝ) ≤ denMatrix t * N := fun k i => by
    have e : ((matrixInProof_195 t k i : ℚ) : ℝ) = (denMatrix t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (MatrixDegreeCalculus.matrixEqDenMatrix t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(denMatrix t : ℝ) * N⌋₊ ≠ 0 := fun hq0Impl => h0 <| by
    have hz : matrixInProof_195 t = 0 := by ext k i; simpa [hq0Impl] using Nat.le_floor (hNormLeX k i)
    have := MatrixDegreeCalculus.matrixEqDenMatrix t
    rw [hz, MatrixDegreeCalculus.matrixEqZero_27] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (denMatrixNeZero t)]
    exact SubmoduleSystem.Sub.matrixEqBot S
  have hle := MatrixDegreeCalculus.integralIdentityLeEvalDistinct d hS hq (t := matrixInProof_195 t) fun k i => Nat.le_floor (hNormLeX k i)
  rw [MatrixDegreeCalculus.supportMonomialEqStep (denMatrixNeZero t) (MatrixDegreeCalculus.matrixEqDenMatrix t)] at hle
  have differentiableOnEqExp : Real.log ⌊(denMatrix t : ℝ) * N⌋₊ ≤ Real.log (denMatrix t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold rationalMapDegreeDefect
  nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (FiniteMassSubmoduleSystem.valueNonneg_5 (M := A.M) (S.map t : A.M.Sub κ))]
theorem degBoundInProof (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.globalImageDefect (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' := by simp only [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.matrixIdentity_86]
  linarith [MatrixDegreeCalculus.degBoundInProof d hS hS']

private theorem logBound_355 [DecidableEq ι] (hS : A.IsStepGenerated S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : StepLogCondition_2 t (|(c : ℝ)| ^ e)) :
    FiniteMassSubmoduleSystem.rank S * Real.log |(c : ℝ)| - 2 * lamBinEntropy (Fintype.card κ + Fintype.card ι) ≤ d.rationalMapDegreeDefect S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.submoduleSystemEqSub_2 hS t l
  rw [h, d.addIdentity_31 hS _ hce, d.matrixEqZero_11 hS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Ne.isUnit hce),
    SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, d.valueEqZero_62 ArithmeticGaussianGeometry.subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.logCardLe (ArithmeticGaussianGeometry.subInProof_16 l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.smulMemMapSmulEq (Ne.isUnit hce), SubmoduleSystem.Sub.matrixEqS, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem absMulAbsPow {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem logIdentity_2 {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem addBound_22 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FiniteMassSubmoduleSystem.rank S * ht p - 2 * lamBinEntropy (2 * e + 1) ≤ d.rationalMapDegreeDefect S (BinaryForms.linearMulMatrix (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.logBound_355 hS (l := BinaryForms.linearMulMatrix (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • BinaryForms.matrixInProof_290 (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, BinaryForms.matrixEqPow_6, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, BinaryForms.matrixInProof_290, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact absMulAbsPow (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← logIdentity_2 h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.logBound_355 hS (l := BinaryForms.linearMulMatrix (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • BinaryForms.matrixInProof_296 (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, BinaryForms.matrixEqPow_3, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, BinaryForms.matrixInProof_296, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact absMulAbsPow (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← logIdentity_2 h (Or.inr ⟨rfl, rfl⟩)] at key

end ArakelovDegree
end ArithmeticProofFramework
