import P.EllipticTranscendence.AuxiliaryFunctionBounds.Arithmetic
import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
import P.EllipticGaloisImages.LargeImageFrames.ModularFormCondition

namespace Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition

open Corollaries Polynomial WeierstrassCurve

theorem nIdentity_33 {K : Type} [Field K] {W : WeierstrassCurve K} (hW : PeriodPairLatticeCondition_2 W)
    {l : AlgebraicClosure K} {v : VariableChange (AlgebraicClosure K)}
    (hvImpl : v • W.baseChange (AlgebraicClosure K) = ⟨0, -(1 + l), 0, l, 0⟩) (ι : AlgebraicClosure K →+* ℂ)
    (L : PeriodPair)
    (hL : (X + C (-(1 + ι l) / 3)) ^ 3 - C (L.g₂ / 4) * (X + C (-(1 + ι l) / 3)) - C (L.g₃ / 4) =
      X * (X - 1) * (X - C (ι l)))
    (β : ℂ) (hβ : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : ∃ n : ℤ, β = n := by
  have e0 := congrArg (eval ((1 + ι l) / 3)) hL
  have e1 := congrArg (eval (1 + (1 + ι l) / 3)) hL
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at e0 e1
  have hu : ι (v.u : AlgebraicClosure K) ≠ 0 := (map_ne_zero ι).2 v.u.ne_zero
  have h4 := congrArg (fun E => ι E.c₄) hvImpl
  have h6Impl := congrArg (fun E => ι E.c₆) hvImpl
  simp only [variableChange_c₄, variableChange_c₆, baseChange, map_c₄, map_c₆, Units.val_inv_eq_inv_val,
    map_mul, map_pow, map_inv₀] at h4 h6Impl
  have k4 : ι (c₄ (⟨0, -(1 + l), 0, l, 0⟩ : WeierstrassCurve (AlgebraicClosure K))) = 12 * L.g₂ := by
    simp only [c₄, b₂, b₄, map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_zero, map_ofNat]
    linear_combination 48 * (e1 - e0)
  have k6 : ι (c₆ (⟨0, -(1 + l), 0, l, 0⟩ : WeierstrassCurve (AlgebraicClosure K))) = 216 * L.g₃ := by
    simp only [c₆, b₂, b₄, b₆, map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_zero, map_ofNat]
    linear_combination 864 * e0
  obtain ⟨L', hmem, g2, continuousLinearMapInProof, -⟩ := latticeEqWeierstrassP L hu
  refine hW (ι.comp (algebraMap K _)) L' ⟨?_, ?_⟩ β fun z hz => (hmem _).2 ?_
  · rw [g2, map_c₄, RingHom.comp_apply, eq_div_iff (by norm_num), mul_assoc, mul_comm L.g₂, ← k4, ← h4]
    field_simp
  · rw [continuousLinearMapInProof, map_c₆, RingHom.comp_apply, eq_div_iff (by norm_num), mul_assoc, mul_comm L.g₃, ← k6, ← h6Impl]
    field_simp
  · rw [mul_left_comm]
    exact hβ _ ((hmem z).1 hz)

def arithmeticInProof_145 (m : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ (6 * m) + 186)

theorem powBoundInProof_190 {A K c k e : ℕ} (hK : K ≤ A ^ 2) (hc : 6 * c ^ 2 ≤ A) (hA : 360 ≤ A)
    (he : 720 * k + 1801 ≤ e) : 6 * c ^ 2 * (360 * K ^ (k + 2)) ^ 360 ≤ A ^ e :=
  calc 6 * c ^ 2 * (360 * K ^ (k + 2)) ^ 360 ≤ A * (A * (A ^ 2) ^ (k + 2)) ^ 360 :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left (Nat.mul_le_mul hA (Nat.pow_le_pow_left hK _)) _)
    _ = A ^ (720 * k + 1801) := by
        rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_succ']
        congr 1
        omega
    _ ≤ A ^ e := Nat.pow_le_pow_right (by omega) he

theorem powBoundInProof_365 {d m : ℕ} (hd : d ≤ m) :
    6 * (10 ^ 1800) ^ 2 * (360 * IsogenyEstimates.CutOutInWeightContainsSpecial (arithmeticInProof_91 (6 * m)) 1 d ^ (IsogenyEstimates.k1Impl + 2)) ^ 360 ≤ arithmeticInProof_145 m := by
  have hm : 6 * m < 2 ^ (6 * m) := Nat.lt_two_pow_self
  have depCondition_6 : 2 ^ 2 ^ 14 ≤ arithmeticInProof_91 (6 * m) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have aevalEqEvalEval : 1024 * (6 * d) ^ 5 ≤ arithmeticInProof_91 (6 * m) :=
    calc 1024 * (6 * d) ^ 5 ≤ 2 ^ 10 * (2 ^ (6 * m)) ^ 5 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 5)
      _ = 2 ^ (10 + 6 * m * 5) := by rw [← pow_mul, ← pow_add]
      _ ≤ arithmeticInProof_91 (6 * m) := Nat.pow_le_pow_right two_pos
          (le_trans (by omega) (Nat.lt_two_pow_self (n := 5000 * 2 ^ (6 * m))).le)
  have hK : IsogenyEstimates.CutOutInWeightContainsSpecial (arithmeticInProof_91 (6 * m)) 1 d ≤ arithmeticInProof_91 (6 * m) ^ 2 := by
    refine Nat.ceil_le.2 ?_
    have : 1024 * arithmeticInProof_91 (6 * m) * (6 * d) ^ (1 + 4) ≤ arithmeticInProof_91 (6 * m) ^ 2 := by
      rw [mul_right_comm, sq]
      exact Nat.mul_le_mul_right _ aevalEqEvalEval
    exact_mod_cast this
  have hc : arithmeticInProof_145 m = arithmeticInProof_91 (6 * m) ^ 2 ^ 186 := by
    unfold arithmeticInProof_145 arithmeticInProof_91
    rw [pow_add 2 _ 186, pow_mul]
  rw [hc]
  exact powBoundInProof_190 hK (le_trans (by decide +kernel) depCondition_6) (le_trans (by decide +kernel) depCondition_6)
    (by decide +kernel)

end Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition
