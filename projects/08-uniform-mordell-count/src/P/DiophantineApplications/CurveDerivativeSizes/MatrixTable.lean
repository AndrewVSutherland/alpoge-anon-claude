module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition2

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aevalEqAlgebraMap_25 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma traceEqAdd_3 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.hOneIdentity_2, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.algebraMapEqAeval_2 a h

private lemma traceEqAeval_7 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [aevalEqAlgebraMap_25, ← Algebra.smul_def, map_smul, traceEqAdd_3, smul_eq_mul]
  simp [mul_comm]

private lemma dualEqAlgebraMap (𝓑 : MatrixIsSymmHermiteHermiteData k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def matrixInProof_875 (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def matrixInProof_880 (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma matrixEqOne_123 (𝓑 : MatrixIsSymmHermiteHermiteData k K) :
    matrixInProof_875 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixInProof_880 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.traceEqRepr l l'
  rw [dualEqAlgebraMap 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, traceEqAeval_7,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [matrixInProof_875, matrixInProof_880]
  ring

private lemma addNeZero_19 (𝓑 : MatrixIsSymmHermiteHermiteData k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem matrixTable_2 : CharZeroMatrixCondition_5 := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := matrixEqOne_123 𝓑
  have matrixInProof_964 : (matrixInProof_875 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have hdetImpl : (matrixInProof_875 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => hdetImpl (by rw [matrixInProof_964, h, map_zero]), fun l' => ?_⟩
  have hadj : (matrixInProof_875 𝓑).adjugate =
      (matrixInProof_875 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixInProof_880 𝓑) := by
    calc (matrixInProof_875 𝓑).adjugate
        = (matrixInProof_875 𝓑).adjugate * (matrixInProof_875 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixInProof_880 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (matrixInProof_875 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixInProof_880 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (matrixInProof_875 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (matrixInProof_875 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [matrixInProof_875, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [matrixInProof_880]
  have hm := addNeZero_19 𝓑
  rw [dualEqAlgebraMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, aevalEqAlgebraMap_25, aevalEqAlgebraMap_25, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← matrixInProof_964]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end Corollaries.Curves
