import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

open MvPolynomial

noncomputable section

theorem hahnSeriesEqOne {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    JInvariantUnlikelyIntersections.I.aevalEqPolynomial ξ (X k) = JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282 (ξ k) k := by
  simp [JInvariantUnlikelyIntersections.I.aevalEqPolynomial, mkDerivation_X]

theorem mvPolynomialIdentity_607 {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    JInvariantUnlikelyIntersections.I.aevalEqPolynomial ξ (JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282 p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282 (ξ k) k := by
  simp only [JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, hahnSeriesEqOne, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem addIdentity_315 {σ : Type} (ξ finiteIndexInProof : σ → Fin 3 → ℚ) :
    JInvariantUnlikelyIntersections.I.aevalEqPolynomial (ξ + finiteIndexInProof) = JInvariantUnlikelyIntersections.I.aevalEqPolynomial ξ + JInvariantUnlikelyIntersections.I.aevalEqPolynomial finiteIndexInProof := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, hahnSeriesEqOne, JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem mvPolynomialDerivationExtEq_2 {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    JInvariantUnlikelyIntersections.I.aevalEqPolynomial (q • ξ) = (q : ℂ) • JInvariantUnlikelyIntersections.I.aevalEqPolynomial ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, hahnSeriesEqOne, JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem valueEqZero_51 {σ : Type} : JInvariantUnlikelyIntersections.I.aevalEqPolynomial (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [hahnSeriesEqOne, JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282]

theorem mvPolynomialMembership_77 {n : ℕ} (α0 : JInvariantUnlikelyIntersections.cardCharZero n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0 :=
  fun u _ => by simp

theorem addMemMvPolynomial_2 {n : ℕ} {α0 : JInvariantUnlikelyIntersections.cardCharZero n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0) (h' : Q' ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0) : Q + Q' ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem subMemMvPolynomial {n : ℕ} {α0 : JInvariantUnlikelyIntersections.cardCharZero n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0) (h' : Q' ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0) : Q - Q' ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem mvPolynomialMembership_71 {n : ℕ} {α0 : JInvariantUnlikelyIntersections.cardCharZero n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0) : c • Q ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

namespace JInvariantUnlikelyIntersections.I

open MvPolynomial

theorem mvPolynomialDerivationExt : JInvariantUnlikelyIntersections.I.ColIdentityCondition_2 := by
  intro σ ξ finiteIndexInProof
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [DerivationCMkDerivationXTheory.hahnSeriesEqOne]
  simp only [DerivationCMkDerivationXTheory.mvPolynomialIdentity_607]
  simp only [JInvariantUnlikelyIntersections.I.colIdentity_4, JInvariantUnlikelyIntersections.I.colIdentity, JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem addIdentityDerivation : JInvariantUnlikelyIntersections.I.MvPolynomialColIdentityCondition := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [DerivationCMkDerivationXTheory.valueEqZero_51]
    exact DerivationCMkDerivationXTheory.mvPolynomialMembership_77 α0 S0
  · intro ξ hξ finiteIndexInProof hAevalIffEval Q hQ
    rw [DerivationCMkDerivationXTheory.addIdentity_315, Derivation.add_apply]
    exact DerivationCMkDerivationXTheory.addMemMvPolynomial_2 (hξ Q hQ) (hAevalIffEval Q hQ)
  · intro q ξ hξ Q hQ
    rw [DerivationCMkDerivationXTheory.mvPolynomialDerivationExtEq_2, Derivation.smul_apply]
    exact DerivationCMkDerivationXTheory.mvPolynomialMembership_71 _ (hξ Q hQ)
  · intro ξ hξ finiteIndexInProof hAevalIffEval Q hQ
    rw [JInvariantUnlikelyIntersections.I.mvPolynomialDerivationExt, Derivation.commutator_apply]
    exact DerivationCMkDerivationXTheory.subMemMvPolynomial (hξ _ (hAevalIffEval Q hQ)) (hAevalIffEval _ (hξ Q hQ))

end JInvariantUnlikelyIntersections.I
