module
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomialIsHomogeneousCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial

namespace MvPolynomialIsHomogeneousCondition_44

theorem taylorEqCoeff_2 {R : Type*} [CommRing R] {p : R[X]} {n : ℕ} (r : R)
    (hp : p.natDegree ≤ n) : (taylor r p).coeff n = p.coeff n := by
  rcases hp.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · have := leadingCoeff_taylor (f := p) (r := r)
    rwa [leadingCoeff, leadingCoeff, natDegree_taylor] at this

theorem resultantIdentity_3 {R : Type*} [CommRing R] (f g : R[X]) (r : R) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at h
  rw [resultant_add_left_deg _ _ _ _ _ (natDegree_taylor f r).le,
    resultant_add_right_deg _ _ _ _ _ (natDegree_taylor g r).le, h,
    resultant_add_left_deg _ _ _ _ _ le_rfl, resultant_add_right_deg _ _ _ _ _ le_rfl,
    taylorEqCoeff_2 r le_rfl, taylorEqCoeff_2 r (Nat.le_add_right _ _)]

variable {k : Type} [Field k] {g : ℕ}

theorem mvPolynomialLeN_4 (v : Fin g → k) {H : MvPolynomial (Fin g) k} {n : ℕ} (hH : H.totalDegree ≤ n) :
    (mvPolynomialInProof_223 v H).natDegree ≤ n := by
  rw [mvPolynomialInProof_223, MvPolynomial.aeval_def, MvPolynomial.eval₂]
  apply (natDegree_sum_le _ _).trans
  apply Finset.sup_le
  intro d hd
  simp only [Function.comp_apply, Polynomial.algebraMap_apply]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have hsum : ∑ i ∈ d.support, d i * 1 ≤ n := by
    simp only [mul_one]
    exact le_trans (Finset.le_sup (f := fun s : Fin g →₀ ℕ => ∑ i ∈ s.support, s i) hd) hH
  refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem mvPolynomialIdentity_142 (v w : Fin g → k) (H : MvPolynomial (Fin g) k) :
    (mvPolynomialInProof_223 v H).map (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (w i)).toRingHom =
      mvPolynomialInProof_223 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_223]
  | add p q hp hq =>
    simp only [mvPolynomialInProof_223, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolynomialInProof_223, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    simp only [map_add, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
    exact add_right_comm _ _ _

theorem mvPolynomialEqTaylor (v : Fin g → k) (c : k) (H : MvPolynomial (Fin g) k) :
    mvPolynomialInProof_223 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((c • v) i)) H) =
      taylor (MvPolynomial.C c) (mvPolynomialInProof_223 v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_223]
  | add p q hp hq =>
    simp only [mvPolynomialInProof_223, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolynomialInProof_223, map_mul] at hp ⊢
    rw [hp, taylor_mul]
    congr 1
    simp only [map_add, map_mul, taylor_mul, taylor_X, taylor_C, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Pi.smul_apply, smul_eq_mul]
    ring

end MvPolynomialIsHomogeneousCondition_44

open MvPolynomialIsHomogeneousCondition_44 in
theorem mvPolynomialAeval_35 : MvPolynomialIsHomogeneousCondition_44 := by
  intro k _ g n v H₁ H₂ h₁ h₂
  have hmapImpl : ∀ w : Fin g → k, MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i))
      (mvPolynomialInProof_177 n v H₁ H₂) = resultant
        (mvPolynomialInProof_223 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₁))
        (mvPolynomialInProof_223 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₂)) n n := by
    intro w
    rw [← mvPolynomialIdentity_142, ← mvPolynomialIdentity_142, resultant_map_map]
    rfl
  refine ⟨fun c => ?_, fun w hw₁ hw₂ => ?_⟩
  · rw [MvPolynomialAevalCondition_16, hmapImpl, mvPolynomialEqTaylor, mvPolynomialEqTaylor]
    exact resultantIdentity_3 _ _ _ (mvPolynomialLeN_4 v h₁.totalDegree_le)
      (mvPolynomialLeN_4 v h₂.totalDegree_le)
  · rw [MvPolynomialAevalCondition_16, hmapImpl]
    rw [MvPolynomialAevalCondition_16] at hw₁ hw₂
    rw [hw₁, hw₂]
    rfl

end Arithmetic.CurveFunctionFields
