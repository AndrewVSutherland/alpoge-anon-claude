import P.NumberFieldAbc.DenominatorBounds.Sized
import P.NumberFieldAbc.DenominatorBounds.System

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm

namespace MvPolynomialIsHomogeneousCondition_11

def l1InProof {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffIdentity_7 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    l1InProof P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) : l1InProof (P + Q) ≤
    l1InProof P + l1InProof Q := by
  classical
  rw [coeffIdentity_7 (P + Q) _ support_add, coeffIdentity_7 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffIdentity_7 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem supportBound_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1InProof]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)

theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1InProof (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1InProof]
  · simp [l1InProof, support_monomial, hc]

theorem supportIdentity_4 {σ : Type} (P : MvPolynomial σ ℤ) : l1InProof (-P) = l1InProof P := by
  simp [l1InProof, support_neg]

theorem renameBound {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : l1InProof (rename e P) ≤
    l1InProof P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, monomialEqNatAbs]

theorem boundedDegreeRename {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded g P) :
    Bounded g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (renameBound e P).trans h.2⟩

theorem boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (supportIdentity_4 P).le.trans h.2⟩

end MvPolynomialIsHomogeneousCondition_11

end Arithmetic.V.EffectiveForm.HeightBounds
