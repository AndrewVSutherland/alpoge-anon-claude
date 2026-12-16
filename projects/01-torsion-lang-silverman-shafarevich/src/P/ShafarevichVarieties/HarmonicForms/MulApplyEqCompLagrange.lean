import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

noncomputable section
open Complex Polynomial
namespace ProjectiveVarieties.Hodge
namespace MinpolyIdentitySubDepCondition
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def subringInProof_2 (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem subringInProof_2.symm (h : subringInProof_2 x y) : subringInProof_2 y x := (add_comm _ _).trans h
theorem subringInProof_2.elimEqMonomial (h : subringInProof_2 x z) (k : subringInProof_2 y z) (c d : ℂ) : subringInProof_2 (c • (x + d • y)) z ∧ subringInProof_2 (c • (x - d • y)) z := by
  unfold subringInProof_2 at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem subringInProof_2.mvPolynomialNeAeval (h : subringInProof_2 x z) (k : subringInProof_2 y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem subringInProof_2.sNeMass (h : subringInProof_2 x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem subringInProof_2.matrixInProof_44 {x y : V →L[ℂ] V} (h : subringInProof_2 x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem aevalEqSupport {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem aevalEqU (hvImpl : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [aevalEqSupport h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [hvImpl] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem mulEqSubring {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem aevalIff_3 (hvImpl : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, subringInProof_2 (c j) (c k)) (ddImpl : ∀ j k, subringInProof_2 (d j) (d k)) (cd : ∀ j k, j ≠ k → subringInProof_2 (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (ddImpl j j).sNeMass, mul_zero, sub_zero]
  have k := fun F => mulEqSubring (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).mvPolynomialNeAeval (cd k j t.symm).symm).mul_right ((cd j k t).mvPolynomialNeAeval (ddImpl j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, hvImpl, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => aevalEqU hvImpl n.zero_le (by simp [hT, h, hvImpl])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [aevalEqSupport a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, aevalEqSupport a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem linearIndependentMemSubmodule {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end MinpolyIdentitySubDepCondition
theorem MinpolyIdentitySubDepCondition.smulSmulLinearCombinationEq {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : normLeSingle Y (I • w) = -I • normLeSingle Y w := by
  ext j
  simp [normLeSingle, Jm, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open MinpolyIdentitySubDepCondition

theorem subringMapInProof : ProjectiveVarietiesCondition_7 → SingleCondition → TopCondition_2 := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, valueEqZero_18, hPrimrecGtZip, -, hPowEqDvd, hZModIdentity_16, hDistBound_14, derivationMatrixGt, hWittVectorEqBy⟩ := dl n V G
  have ii : ∀ w w', subringInProof_2 (G.lieLeNorm w) (G.lieLeNorm w') ∧ subringInProof_2 (G.singleInProof_2 w) (G.lieLeNorm w') ∧ subringInProof_2 (G.singleInProof_2 w) (G.singleInProof_2 w') := fun w w' =>
    have p := fun X => subringInProof_2.elimEqMonomial (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(subringInProof_2.elimEqMonomial (p w).2.symm (p _).2.symm _ _).2, (subringInProof_2.elimEqMonomial (p w).2.symm (p _).2.symm _ _).1, (subringInProof_2.elimEqMonomial (p w).1.symm (p _).1.symm _ _).1⟩
  have aaImpl : ∀ j w, G.a j * G.lieLeNorm w + G.lieLeNorm w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have bbImpl : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [cjImpl, totalDegreeEqElim, e]
    norm_num))
  have differentiableOnIdentity : ∀ j k, subringInProof_2 (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [totalDegreeEqElim, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((aaImpl j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [NormedAddCommGroupNormedSpaceCond.N, NormedAddCommGroupNormedSpaceCond.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, continuousLinearMapInProof⟩ := aevalIff_3 (v := existsIdealMvPolynomial n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.eeImpl _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (bbImpl j k).trans (by simp [t]))
    (fun j => (bbImpl j j).trans (by simp)) fun u => by
      simp [NormedAddCommGroupNormedSpaceCond.N, NormedAddCommGroupNormedSpaceCond.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, subgroupInProof_2⟩ := aevalIff_3 (v := existsIdealMvPolynomial n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.eeImpl _ _) (fun j k t => subringInProof_2.symm ((aaImpl k _).trans (by simp [t.symm]))) a1 t2
  have cardLeIntermediateField : G.q G.top G.top = 1 := G.topEqOne_2
  have liftExistsNatGe : ∀ w j, G.a j (G.lieLeNorm w G.top) = w j • G.top := fun w j => by simpa [(hDistBound_14 j).1] using DFunLike.congr_fun (aaImpl j w) G.top
  refine ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, fun u h p => ?_, fun w j => ⟨liftExistsNatGe w j, ((ii _ w).2.1.matrixInProof_44 _).trans (by rw [show G.singleInProof_2 _ G.top = 0 from (hDistBound_14 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, primrecGtPair, -, -, -, powBoundInProof_23, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (degreeOfEqMinpoly n 1 (G.N + G.h) u) = existsIdealMvPolynomial n 1 • degreeOfEqMinpoly n 1 (G.N + G.h) u := DFunLike.congr_fun (primrecGtPair 1) u
    rw [p, t2, existsIdealMvPolynomial, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : submoduleInProof_3 (G.N + G.h) (G.a j) 2 := by
      rw [submoduleInProof_3, add_mul, mul_add, add_sub_add_comm, (hPrimrecGtZip j).1, (hPrimrecGtZip j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (degreeOfEqMinpoly n 1 (G.N + G.h) u) = degreeOfEqMinpoly n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((powBoundInProof_23 _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := derivationMatrixGt (G.a j u) fun k => ⟨(subgroupInProof_2 _).1 f.symm k, by rw [(differentiableOnIdentity j k).symm.matrixInProof_44, h, map_zero, neg_zero]⟩
    simp [e, cardLeIntermediateField]
  · have k : G.flipCondition Y G.top = ∑ j, G.e (totalDegreeEqElim j ∘L normLeSingle Y) (G.a' j G.top) := sum_apply _ _ _
    have mvPolynomialAddBound : ∀ ξ, submoduleInProof_3 G.h (G.e ξ) 1 := fun ξ => by
      rw [submoduleInProof_3, valueEqZero_18, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.flipCondition Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (mvPolynomialAddBound _), wt (hPrimrecGtZip j).2.2.2.2.2.2.1, hZModIdentity_16]
    have n1 : G.N (G.flipCondition Y G.top) = existsIdealMvPolynomial n 1 • G.flipCondition Y G.top := by rw [wt (hWittVectorEqBy Y).1, hPowEqDvd, map_smul, ← add_smul, existsIdealMvPolynomial, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => linearIndependentMemSubmodule fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨aevalEqU (v := existsIdealMvPolynomial n) (fun _ => rfl) n0 (by simp [h0, n1]), aevalEqU (v := existsIdealMvPolynomial n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : normLeSingle Y (Pi.single l 1) = 0 from ⟨e, by rw [smulSmulLinearCombinationEq, e, smul_zero]⟩
    ext j
    have e : G.e (totalDegreeEqElim j ∘L normLeSingle Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [subringInProof_2.matrixInProof_44 (x := G.a j) (G.eeImpl _ _), NormedAddCommGroupNormedSpaceCond.a', liftExistsNatGe, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (totalDegreeEqElim j ∘L normLeSingle Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.singleInProof_2 _ G.top = 0 from (hDistBound_14 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, cardLeIntermediateField, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, smulSmulLinearCombinationEq] at f
    replace f : 0 = 1 / 2 * (normLeSingle Y (Pi.single l 1) j + I * (-I * normLeSingle Y (Pi.single l 1) j)) := f
    show normLeSingle Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * normLeSingle Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.lieLeNorm w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [subringInProof_2.matrixInProof_44 (x := G.a j) (y := G.b k) (G.eeImpl _ _), liftExistsNatGe, map_smul]
  simp only [NormedAddCommGroupNormedSpaceCond.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end ProjectiveVarieties.Hodge
