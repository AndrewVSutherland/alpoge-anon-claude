import P.EffectiveAbelianVarieties.RiemannForms.ComputableConditionCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField in
def NumberFieldDimCondition_5 (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) → OpensSurjSurjectiveData (U := U) t u → P u.ker

def ComputableCondition_36 : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, NumberFieldDimCondition_5 b n (MatrixDetCondition_19 (H n) (R n))

def ComputableAddSubgroupCondition_4 : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ NumberFieldDimCondition_5 b n fun {g} Λ => ∃ Λ' ∈ S g, AddSubgroupCondition_2 Λ Λ'

end ExplicitAbelianVarieties
