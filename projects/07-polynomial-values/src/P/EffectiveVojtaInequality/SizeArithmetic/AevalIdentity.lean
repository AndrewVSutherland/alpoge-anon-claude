module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial

namespace SizeCalculus

namespace SubmoduleColIdentityCondition

open Arithmetic.WittVectorMethod.NumberFieldSide Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory

variable {τ K : Type} [Field K] (y : τ → K)

def aevalIdentity_20 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem aevalIdentityEqAeval (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (aevalIdentity_20 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20]

theorem aevalIdentityEqPolynomial (P : MvPolynomial (Option τ) ℤ) :
    aevalIdentity_20 y (pderiv none P) = (aevalIdentity_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20, Derivation.leibniz] <;> ring

theorem pderivLeSupportCoeff {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ supportCoeff ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [supportCoeff] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderivEqZero _ i).trans ih.1, (supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem powBoundInProof_1738 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have hidImpl : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidImpl 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end SubmoduleColIdentityCondition

theorem aevalIdentityInjective : LiftCountCondition_5 := by
  intro G G' hG E g x ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩
  set q := SubmoduleColIdentityCondition.aevalIdentity_20 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot x := by rw [Polynomial.IsRoot, hq, SubmoduleColIdentityCondition.aevalIdentityEqAeval]; exact hAevalIdentity_5
  set m := q.rootMultiplicity x with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Impl).mpr oneLeExpExp
  have hNeInProof : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq0Impl)
  have hmgImpl : m ≤ g := by
    have hdegImpl : m ≤ q.natDegree := by
      by_contra h
      exact hNeInProof (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegImpl.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans boundedDegree_138.1
  have hiterImpl : ∀ k, SubmoduleColIdentityCondition.aevalIdentity_20 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', SubmoduleColIdentityCondition.aevalIdentityEqPolynomial, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := SubmoduleColIdentityCondition.pderivLeSupportCoeff none boundedDegree_138 (m - 1)
    have hG' := SubmoduleColIdentityCondition.leAddRightLeSelfPowLe hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((SubmoduleColIdentityCondition.powBoundInProof_1738 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← SubmoduleColIdentityCondition.aevalIdentityEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← SubmoduleColIdentityCondition.aevalIdentityEqAeval, hiterImpl, Nat.succ_eq_add_one, hsucc]
    exact hNeInProof

end SizeCalculus
end Arithmetic.V.EffectiveForm
