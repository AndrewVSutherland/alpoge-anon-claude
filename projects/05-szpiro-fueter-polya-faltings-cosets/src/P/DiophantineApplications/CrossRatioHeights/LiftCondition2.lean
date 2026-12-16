module
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvPolynomialIdentity_5 {σ : Type} [Fintype σ] {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous δ) (c : F) (v : σ → F) : eval (c • v) p = c ^ δ * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← hdegImpl, hw]
  ring

private theorem vIdentity_78 {u v : Fin 2 → F} (hu : u ≠ 0) (h : mLeLog u v = 0) :
    ∃ c : F, v = c • u := by
  unfold mLeLog at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have hv0Impl : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i <;> simp [hv0Impl, h0, h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · show v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

namespace MvPolynomialIsHomogeneousAlgebraic_2

variable (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)

private theorem liftIdentity_8 (c : F) (x : Fin 2 → F) : f.lift (c • x) = c ^ δ • f.lift x := by
  funext e
  simp [lift, mvPolynomialIdentity_5 (f.homogeneous e)]

private theorem liftNeZero {x : Fin 2 → F} (hx : x ≠ 0) : f.lift x ≠ 0 := by
  intro h
  apply hx
  have hz := f.coprime (fun i => algebraMap F (AlgebraicClosure F) (x i)) fun e => by
    have he := congrFun h e
    simp only [lift, Pi.zero_apply] at he
    have hc := eval₂_comp_left (algebraMap F (AlgebraicClosure F)) (RingHom.id F) x (f.form e)
    rw [RingHom.comp_id] at hc
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
    calc _ = algebraMap F (AlgebraicClosure F) (eval x (f.form e)) := hc.symm
      _ = 0 := by rw [he, map_zero]
  funext i
  have := congrFun hz i
  simpa using this

private theorem liftEqZero_8 {u v : Fin 2 → F} (hu : u ≠ 0) (h : mLeLog u v = 0) :
    mLeLog (f.lift u) (f.lift v) = 0 := by
  obtain ⟨c, rfl⟩ := vIdentity_78 hu h
  rw [liftIdentity_8]
  simp only [mLeLog, Pi.smul_apply, smul_eq_mul]
  ring

private theorem liftNeZero_2 {x : Fin 2 → F} (hx : x ≠ 0) (n : ℕ) : f.lift^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.liftNeZero ih

end MvPolynomialIsHomogeneousAlgebraic_2

theorem liftCondition_187 : LiftCondition_118 := by
  intro F _ δ f x ⟨hx, i, j, hij, h⟩
  refine ⟨f.liftNeZero hx, i, j, hij, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  exact f.liftEqZero_8 (f.liftNeZero_2 hx i) h

end Arithmetic.PreperiodicPoints
