import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldCardCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.SumAlgEquivBind
set_option autoImplicit false

namespace EffectiveElimination.C.SumAlgEquivSumAssocTheory
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem boundedDegree_14 (h : g ≤ g') (p : Bounded g P) : Bounded g' P := (fromBlocksIdentity σ σ g g' P P).1 h p
theorem boundedDegreeMvPolynomial_7 : Bounded g (0 : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ g g 0 0).2.1
theorem boundedDegreeMvPolynomial_9 (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ 0 0 0 0).2.2.1 i
theorem boundedDegreeMvPolynomial_10 : Bounded 0 (1 : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem boundedDegree_23 (p : Bounded g P) (q : Bounded g Q) : Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (fromBlocksIdentity σ σ g g P (-Q)).2.2.2.2.2.1 p ((fromBlocksIdentity σ σ g g Q Q).2.2.2.2.1 q)
theorem boundedDegree_19 (p : Bounded g P) (q : Bounded g' Q) : Bounded (g + g') (P * Q) := (fromBlocksIdentity σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem boundedDegree_20 (p : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := (fromBlocksIdentity σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem boundedDegreeRename_4 (p : Bounded g P) (f : σ → τ) : Bounded g (rename f P) := (fromBlocksIdentity σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem boundedDegreeAeval (p : Bounded g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (fromBlocksIdentity σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem boundedDegreeCard_2 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, Bounded g (f i)) :
    Bounded (g + card τ) (∑ i, f i) ∧ Bounded (card τ * g) (∏ i, f i) :=
  (fromBlocksIdentity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem boundedDegreeCard_4 [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, Bounded g (M i j)) :
    Bounded (card τ * (g + card τ)) M.det := (fromBlocksIdentity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem boundedDegreeSumAlgEquiv_3 {R : MvPolynomial (σ ⊕ τ) ℤ} (q : Bounded g R) (a) : Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (fromBlocksIdentity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end EffectiveElimination.C.SumAlgEquivSumAssocTheory
