module

public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace

open Polynomial

variable {F : Type} [Field F]

private noncomputable def endInProof_19 : Module.End F (ℕ → F) :=
  LinearMap.funLeft F F fun k : ℕ => k + 1

private theorem powEqAdd_34 (n : ℕ) (s : ℕ → F) (k : ℕ) :
    ((endInProof_19 : Module.End F (ℕ → F)) ^ n) s k = s (k + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [endInProof_19, LinearMap.funLeft_apply, add_assoc]

private def arithmeticRoth_106 (a : F) (j : ℕ) : ℕ → F := fun k => (k : F) ^ j * a ^ k

private theorem subEqRange (a : F) (j : ℕ) :
    aeval (endInProof_19 : Module.End F (ℕ → F)) (X - C a) (arithmeticRoth_106 a j) =
      ∑ i ∈ Finset.range j, (a * (j.choose i : F)) • arithmeticRoth_106 a i := by
  funext k
  have h1 := powEqAdd_34 (F := F) 1 (arithmeticRoth_106 a j) k
  rw [pow_one] at h1
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_apply]
  have hsum : ∑ i ∈ Finset.range j, a * (j.choose i : F) * arithmeticRoth_106 a i k =
      a ^ (k + 1) * ∑ i ∈ Finset.range j, (k : F) ^ i * (j.choose i : F) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [arithmeticRoth_106]
    ring
  rw [hsum]
  simp only [arithmeticRoth_106, Nat.cast_add, Nat.cast_one]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
  simp only [one_pow, mul_one, Nat.cast_one]
  ring

private theorem powEqZero_34 (a : F) (m : ℕ) :
    ∀ j < m, aeval (endInProof_19 : Module.End F (ℕ → F)) ((X - C a) ^ m) (arithmeticRoth_106 a j) = 0 := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro j hj
    rw [pow_succ, map_mul, Module.End.mul_apply, subEqRange, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, ih i (by simp at hi; omega), smul_zero]

private theorem polynomialMapSub (N : ℕ) (c : Fin N → ℤ) (s : ℕ → F)
    (h : aeval (endInProof_19 : Module.End F (ℕ → F))
      ((revInProof_2 N c).map (Int.castRingHom F)) s = 0) : RevCondition N c s := by
  intro k
  have hk := congrFun h k
  simp only [revInProof_2, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_sub, map_pow, aeval_X,
    map_sum, map_mul, aeval_C, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hk
  simp only [eq_intCast, powEqAdd_34, sub_eq_zero] at hk
  exact hk

theorem mulCommMapMul : RevCastRingHomCondition := by
  intro F _ N c a m _ hdvd j hj
  obtain ⟨g, hg⟩ := hdvd
  apply polynomialMapSub
  rw [hg, mul_comm, map_mul, Module.End.mul_apply]
  rw [show (fun k : ℕ => (k : F) ^ j * a ^ k) = arithmeticRoth_106 a j from rfl,
    powEqZero_34 a m j hj, map_zero]

end Arithmetic.Roth.Subspace
