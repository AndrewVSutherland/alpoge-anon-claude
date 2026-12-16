import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialValuationCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem WittVectorMvPolynomialCondition.addGt_42 (h : subringMvPolynomial Ω) (hF : WittVectorMvPolynomialCondition N Ω k F) (hG : WittVectorMvPolynomialCondition N Ω k G) (a : V (Fin g)) :
    WittVectorMvPolynomialCondition N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = algebraicIndependentEqZero k a F x * algebraicIndependentEqZero k (-a) G x := by
    rw [algebraicIndependentEqZero, algebraicIndependentEqZero, mul_mul_mul_comm, ← addEqMul, ← neg_one_smul ℝ a, symIdentity, neg_one_smul, ← sub_eq_add_neg]
    simp [oneIdentity]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, epImpl⟩ := hF.differentiableAtGtTop.algebraicIndependentEqZero h a
    obtain ⟨q, hq, eq⟩ := hG.differentiableAtGtTop.algebraicIndependentEqZero h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [epImpl, eq, mul_mul_mul_comm, ← addEqMul]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), algebraicIndependentEqZero, algebraicIndependentEqZero, algebraicIndependentEqZero, mul_mul_mul_comm, ← addEqMul,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, symIdentity_7, symIdentity_7,
      symIdentity_3]
    congr 2
    push_cast
    ring

theorem WittVectorMvPolynomialCondition.valueEqZero_212 (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : WittVectorMvPolynomialCondition N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (valuationIdentityNeZero h hN N₀ ((J - s.1) • a - s.1 • a))
  have := WittVectorMvPolynomialCondition.finrankLeNcard h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.addGt_42 h (mul_one k ▸ (valuationIdentityGt h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def negOneSmul (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem MatrixValuationIdentityDenseLogData.evalEqZero_9 {L : Type} [Field L] (o : MatrixValuationIdentityDenseLogData g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (toLexInProof (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < negOneSmul g N k, eval (valuationIdentity_4 N o.Ω (j • o.a)) Q = 0) (x) : eval (valuationIdentity_4 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((formInProof_4 o.pNeEval hN id hQ).valueEqZero_212 o.pNeEval hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end ExplicitAbelianVarieties
