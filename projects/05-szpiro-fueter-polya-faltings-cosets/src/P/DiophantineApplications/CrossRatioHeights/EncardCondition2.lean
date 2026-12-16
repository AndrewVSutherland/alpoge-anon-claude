module

public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvPolynomialIdentity_5 {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← hdegImpl, hw]
  ring

private theorem mulIdentity_809 (a b : F) (x y : Fin 2 → F) : mLeLog (a • x) (b • y) = a * b * mLeLog x y := by
  simp only [mLeLog, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vIdentity_53 {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem vIdentity_51 {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace MvPolynomialIsHomogeneousAlgebraic_2

private theorem liftIdentity_8 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact mvPolynomialIdentity_5 (f.homogeneous e) a x

private theorem liftIdentity_21 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, liftIdentity_8, ← pow_mul, pow_succ]

private theorem liftCondition_192 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) {a : F} {x : Fin 2 → F} (h : f.LiftCondition_2 (a • x)) :
    f.LiftCondition_2 x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [liftIdentity_21, liftIdentity_21, mulIdentity_809] at hb
  simpa [ha] using hb

end MvPolynomialIsHomogeneousAlgebraic_2

open Classical in
private def affineSpaceCoord (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem injectiveAffineSpaceCoord : Function.Injective (affineSpaceCoord (F := F)) := by
  intro P Q h
  unfold affineSpaceCoord at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have hAevalGtElim : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [vIdentity_51 hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← vIdentity_51 hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ hAevalGtElim]
      _ = P.rep := (vIdentity_51 hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← vIdentity_53 hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (vIdentity_53 hP).symm

theorem encardCondition : EncardCondition_4 := by
  intro F _ δ f S B hS hB
  have himgImpl : affineSpaceCoord '' {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold affineSpaceCoord
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, vIdentity_53 h] at hP
      exact f.liftCondition_192 hP
  unfold MvPolynomialIsHomogeneousAlgebraic_2.ProjectivizationLiftCondition
  calc _ = (affineSpaceCoord '' {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep}).encard :=
        (injectiveAffineSpaceCoord.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard himgImpl
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end Arithmetic.PreperiodicPoints
