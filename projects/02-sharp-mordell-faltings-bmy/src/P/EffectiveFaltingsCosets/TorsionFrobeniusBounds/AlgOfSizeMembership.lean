module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_5
open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalMemA_2 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem algOfSizeMembership_2 {G : ℕ → ℕ} (hG : SizeCalculus.ModelCondition G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ AlgOfSize g y (D (y i))) {x : K} (hx : x ∈ L) (hs : AlgOfSize g y x) :
    D x ∈ L ∧ AlgOfSize (G g) y (D x) := by
  let B : FieldCharZeroCharZeroQuotData := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : SizeCalculus.DerivationFamCondition G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : SizeCalculus.SubmoduleColIdentityCondition G) B g x hs
  have hValuePos_33 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have hNeInProof : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have hDx : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff hNeInProof]
    linear_combination -hchain
  rw [hDx]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (aevalMemA_2 L _ hValuePos_33 _) (hD i).1))
    (aevalMemA_2 L _ hValuePos_33 _)

end Corollaries.LogCotangent.GCondition_5
