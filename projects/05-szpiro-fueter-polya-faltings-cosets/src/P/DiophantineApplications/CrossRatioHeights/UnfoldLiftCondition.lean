module
public import P.DiophantineApplications.CrossRatioHeights.DepConditionLiouvilleCondition
public import P.DiophantineApplications.CrossRatioHeights.LiftCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

namespace CharZeroIntermediateFieldCondition_39

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem evalEqPolynomial (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem formGt (u w : Fin 2 → E) :
    mLeLog (fun i => (u i : F)) (fun i => (w i : F)) = ((mLeLog u w : E) : F) := by
  simp [mLeLog]

omit [CharZero F] in
private theorem mulIdentity_809 (a b : F) (u w : Fin 2 → F) :
    mLeLog (a • u) (b • w) = a * b * mLeLog u w := by
  simp only [mLeLog, Pi.smul_apply, smul_eq_mul]
  ring

private theorem liftIdentity_36 {δ : ℕ} {f : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {h : MvPolynomialIsHomogeneousAlgebraic_2 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [MvPolynomialIsHomogeneousAlgebraic_2.lift, Pi.smul_apply, smul_eq_mul]
  rw [evalEqPolynomial, hf e, eval_mul, eval_C]

private theorem liftDistinct {δ : ℕ} {f : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {h : MvPolynomialIsHomogeneousAlgebraic_2 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := liftDistinct hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftIdentity_36 hf, hx,
      liftCondition_179 F δ f a, smul_smul]

private theorem iffNotCongr (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end CharZeroIntermediateFieldCondition_39

theorem unfoldLiftCondition_2 : CharZeroIntermediateFieldCondition_39 := by
  intro F _ _ E δ f h c hc hf x
  unfold MvPolynomialIsHomogeneousAlgebraic_2.LiftCondition_2
  rw [CharZeroIntermediateFieldCondition_39.iffNotCongr]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := CharZeroIntermediateFieldCondition_39.liftDistinct hf hc x i
  obtain ⟨b, hb, hj⟩ := CharZeroIntermediateFieldCondition_39.liftDistinct hf hc x j
  have key := CharZeroIntermediateFieldCondition_39.mulIdentity_809 a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, CharZeroIntermediateFieldCondition_39.formGt] at key
  have hE : ((mLeLog (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      mLeLog (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end Arithmetic.PreperiodicPoints
