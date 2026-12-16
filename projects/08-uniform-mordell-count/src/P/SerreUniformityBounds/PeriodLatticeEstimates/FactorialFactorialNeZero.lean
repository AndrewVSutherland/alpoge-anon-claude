module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

open Polynomial

private lemma iteratedDerivEqFactorial_4 {F : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt F p x) (k : ℕ)
    (v : Fin 2 → ℂ) :
    iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = k.factorial * p k (fun _ => v) := by
  set u : ℂ →L[ℂ] (Fin 2 → ℂ) := (1 : ℂ →L[ℂ] ℂ).smulRight v with hu
  have h0 : HasFPowerSeriesAt (fun y => F (x + y)) p (u 0) := by
    have h := hp.comp_sub (-x)
    simp only [sub_neg_eq_add, add_neg_cancel] at h
    have e : (fun y => F (x + y)) = fun z => F (z + x) := funext fun y => by rw [add_comm]
    rw [map_zero, e]
    exact h
  obtain ⟨r, hr⟩ := h0.compContinuousLinearMap
  have hfunImpl : ((fun y => F (x + y)) ∘ u) = fun t : ℂ => F (x + t • v) := by
    funext t
    simp [hu]
  have h1 := hr.factorial_smul 1 k
  rw [hfunImpl] at h1
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, FormalMultilinearSeries.compContinuousLinearMap_apply]
  simp only [hu, nsmul_eq_mul, mul_eq_mul_left_iff, Nat.cast_eq_zero]
  left
  congr 1
  funext i
  simp

private lemma natDegreeEqAdd_2 {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) ℂ) (u w : Fin 2 → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ k ∧ ∀ z : ℂ, P.eval z = f (fun _ => u + z • w) := by
  refine ⟨∑ s : Finset (Fin k), C (f (s.piecewise (fun _ => u) (fun _ => w))) * X ^ sᶜ.card, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    simpa using Finset.card_le_univ sᶜ
  · intro z
    have hsum : (fun _ : Fin k => u + z • w) = (fun _ => u) + (fun _ => z • w) := rfl
    rw [hsum, f.map_add_univ, eval_finsetSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hAevalEqPow : s.piecewise (fun _ : Fin k => u) (fun _ => z • w) =
        sᶜ.piecewise (fun i => z • s.piecewise (fun _ : Fin k => u) (fun _ => w) i)
          (s.piecewise (fun _ => u) (fun _ => w)) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hAevalEqPow, f.map_piecewise_smul, eval_mul, eval_C, eval_pow, eval_X, Finset.prod_const, smul_eq_mul,
      mul_comm]

theorem factorialFactorialNeZero_2 : AnalyticAtIteratedDerivCondition := by
  intro F x k hF hdir v
  obtain ⟨p, hp⟩ := hF
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have periodPair : ∀ z : ℂ, (![1, 0] : Fin 2 → ℂ) + z • ![0, 1] = ![1, z] := by
    intro z
    ext i
    fin_cases i <;> simp
  have hA : ∀ z : ℂ, p k (fun _ => ![1, z]) = 0 := by
    obtain ⟨P, hdegImpl, logHeightLeFinrank⟩ := natDegreeEqAdd_2 (p k) ![1, 0] ![0, 1]
    have hP : P = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        (f := fun i : Fin (k + 1) => ((i : ℕ) : ℂ)) ?_ ?_ ?_
      · intro i j h
        have h' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := h
        exact Fin.ext (by exact_mod_cast h')
      · intro i
        have h := hdir i (Nat.lt_succ_iff.mp i.2)
        rw [iteratedDerivEqFactorial_4 hp] at h
        rw [logHeightLeFinrank, periodPair]
        exact (mul_eq_zero.mp h).resolve_left hk
      · simpa using Nat.lt_succ_of_le hdegImpl
    intro z
    rw [← periodPair, ← logHeightLeFinrank, hP, eval_zero]
  obtain ⟨Q, -, hQ⟩ := natDegreeEqAdd_2 (p k) v ![1, 0]
  have hAevalGtElim : Q = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (-(v 0))).infinite_compl.mono fun z hz => ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have hNeInProof : v 0 + z ≠ 0 := fun h => hz (by linear_combination h)
    have hvImpl : v + z • (![1, 0] : Fin 2 → ℂ) = (v 0 + z) • ![1, v 1 / (v 0 + z)] := by
      ext i
      fin_cases i
      · simp
      · simp
        field_simp
    show IsRoot Q z
    rw [IsRoot, hQ, hvImpl]
    rw [show (fun _ : Fin k => (v 0 + z) • (![1, v 1 / (v 0 + z)] : Fin 2 → ℂ)) =
        fun i => (fun _ => v 0 + z) i • (fun _ => (![1, v 1 / (v 0 + z)] : Fin 2 → ℂ)) i from rfl,
      ContinuousMultilinearMap.map_smul_univ, hA, smul_zero]
  have h := hQ 0
  simp only [zero_smul, add_zero] at h
  rw [iteratedDerivEqFactorial_4 hp, ← h, hAevalGtElim, eval_zero, mul_zero]

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
