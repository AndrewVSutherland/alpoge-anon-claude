module
public import P.SmallPlaneModels.DifferentialsAndResidues.IffSubLtOut
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem powNeZero_16 (hx : CoeffSubfieldCondition k x) (h : F) :
    x ^ (p - 1) + derivationRatFunc k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = derivationRatFunc k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := powEqOne_5 p hx
  rw [hneg, valueEqZero_432 p hx] at h1
  exact zero_ne_one h1

theorem fEqPow_2 (hx : CoeffSubfieldCondition k x) {f : F} (hf : derivationRatFunc k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := sumIdentity_45 p hx f
  have hD : ∀ i : ℕ, x * derivationRatFunc k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, oneIdentity_3 hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have isIntegralInProof_184 : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * derivationRatFunc k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, powEqZero_3 p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, isIntegralInProof_184]
    ring
  rw [hf, mul_zero] at hsum
  have hzeroImpl : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have hcoefImpl := (sumIdentity_45 p hx 0).unique hsum hzeroImpl
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun hcoefImpl i
    have hNeInProof : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left hNeInProof
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end Arithmetic.CurveReduction
