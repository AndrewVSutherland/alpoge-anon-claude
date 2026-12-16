module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def cMulXEqMonomial (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem addIdentity_808 (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    cMulXEqMonomial wt (β + β') = cMulXEqMonomial wt β + cMulXEqMonomial wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem valueEqZero_814 (wt : J → M → ℤ) : cMulXEqMonomial wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive MvPolynomialTermMonomialIhaCases (S : ProjectiveVarietiesCondition_2 R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + cMulXEqMonomial wt β) ρ l → MvPolynomialTermMonomialIhaCases S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      MvPolynomialTermMonomialIhaCases S wt α ρ l a → MvPolynomialTermMonomialIhaCases S wt α ρ l b → MvPolynomialTermMonomialIhaCases S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → MvPolynomialTermMonomialIhaCases S wt α ρ l a → MvPolynomialTermMonomialIhaCases S wt α ρ' l' a

variable {S : ProjectiveVarietiesCondition_2 R M L} {wt : J → M → ℤ}

private theorem termZeroMem (α : M → ℤ) (ρ : ℝ) (l : ℕ) : MvPolynomialTermMonomialIhaCases S wt α ρ l 0 := by
  simpa using MvPolynomialTermMonomialIhaCases.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem termMapNeg {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : MvPolynomialTermMonomialIhaCases S wt α ρ l a) : MvPolynomialTermMonomialIhaCases S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact MvPolynomialTermMonomialIhaCases.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact MvPolynomialTermMonomialIhaCases.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact MvPolynomialTermMonomialIhaCases.mono _ ρ ρ' l l' _ hρ hl ih

private theorem monomialInProof_13 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : MvPolynomialTermMonomialIhaCases S wt α ρ l a) (hc : c ∈ S.V (β + cMulXEqMonomial wt γ) ρ' l') :
    MvPolynomialTermMonomialIhaCases S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine MvPolynomialTermMonomialIhaCases.term _ _ _ _ _ ?_
    have hw : α + β + cMulXEqMonomial wt (δ + γ) = (α + cMulXEqMonomial wt δ) + (β + cMulXEqMonomial wt γ) := by
      rw [addIdentity_808]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact MvPolynomialTermMonomialIhaCases.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact MvPolynomialTermMonomialIhaCases.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem termMonomial {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : MvPolynomialTermMonomialIhaCases S wt α ρ l a) (hb : MvPolynomialTermMonomialIhaCases S wt β ρ' l' b) :
    MvPolynomialTermMonomialIhaCases S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact monomialInProof_13 ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact MvPolynomialTermMonomialIhaCases.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact MvPolynomialTermMonomialIhaCases.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem coeffMemAdd_10 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : MvPolynomialTermMonomialIhaCases S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + cMulXEqMonomial wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem cApplyTerm {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    MvPolynomialTermMonomialIhaCases S wt α ρ l (C c) := by
  rw [C_apply]
  exact MvPolynomialTermMonomialIhaCases.term α ρ l 0 c (by rwa [valueEqZero_814, add_zero])

private def mvPolynomialInProof_711 (S : ProjectiveVarietiesCondition_2 R M L) (wt : J → M → ℤ) : ProjectiveVarietiesCondition_2 (MvPolynomial J R) M L where
  V α ρ l := {a | MvPolynomialTermMonomialIhaCases S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := MvPolynomialTermMonomialIhaCases.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := termZeroMem α ρ l
  one_mem := by
    rw [← C_1]
    exact cApplyTerm S.one_mem
  neg_mem _ _ _ _ ha := termMapNeg ha
  add_mem α ρ l a b ha hb := MvPolynomialTermMonomialIhaCases.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := termMonomial ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact cApplyTerm (S.inv_mem j hj)

private theorem mvPolynomialIff_37 {S : ProjectiveVarietiesCondition_2 R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (mvPolynomialInProof_711 S wt).V α ρ l ↔ MvPolynomialTermMonomialIhaCases S wt α ρ l a :=
  Iff.rfl

theorem liftCondition_124 : LiftCondition_65 := by
  intro argumentInProof_13 R M _ _ L S n J wt
  refine ⟨mvPolynomialInProof_711 S wt, fun α ρ l a ha => cApplyTerm ha, fun j => ?_, ?_,
    fun α ρ l H hH β => coeffMemAdd_10 hH β⟩
  · refine MvPolynomialTermMonomialIhaCases.term _ _ _ _ _ ?_
    have hw : -wt j + cMulXEqMonomial wt (Finsupp.single j 1) = 0 := by
      simp [cMulXEqMonomial, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (argumentInProof_13 (MvPolynomial J R) M L (mvPolynomialInProof_711 S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => mvPolynomialIff_37.2 (MvPolynomialTermMonomialIhaCases.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end Corollaries.Curves
