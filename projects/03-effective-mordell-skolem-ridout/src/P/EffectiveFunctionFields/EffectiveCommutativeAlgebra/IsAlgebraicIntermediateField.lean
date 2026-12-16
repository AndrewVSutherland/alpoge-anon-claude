module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm

section cardinalInProof_3
variable {σ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 hg h

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (boundedDegree_2 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegreeMvPolynomial_5 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem boundedDegreeMembership_2 {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem boundedDegreeCard_10 {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    Bounded (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  boundedDegreeMembership_2 _ _ fun i _ => boundedDegree (boundedDegreeMvPolynomial i) hg

theorem boundedDegreeMvPolynomial_8 (i : σ) (k : ℕ) : Bounded k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial i) k

end cardinalInProof_3

section Elements
variable {G : ℕ → ℕ}

theorem algOfSize {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, boundedDegree hb hg, he⟩

theorem algOfSizeAeval (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, AlgOfSize g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded g P) :
    AlgOfSize (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, boundedDegreeMvPolynomial_2 g, by simp, by simp⟩

theorem algOfSizeMembership (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, AlgOfSize g E.y (w l)) (hg : 1 ≤ g) : AlgOfSize (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := algOfSizeAeval hR E (fun l => algOfSize (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (boundedDegreeCard_10 (ι := ι) hg)
  simpa using h

theorem isAlgebraicIntermediateField (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {x : E.K} (h : AlgOfSize g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact hDepPos_3 (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end Arithmetic.EffectiveAlgebra.Order
