module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos

@[expose] public section

namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalNeZero_34 {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData)
    {ι κ : Type} (W : ι → E.K) (ringHomSubtypeEq : E.τ → ι) (hτ : W ∘ ringHomSubtypeEq = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, AlgOfSize (EffectiveFormImpl.effectiveForm_4 G m) E.y (W l))
    (ha : ∀ j, AlgOfSize (EffectiveFormImpl.effectiveForm_4 G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : Bounded (EffectiveFormImpl.effectiveForm_4 G m) A) (hA0Impl : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : Specialises (Sum.elim W a) (Sum.elim x b))
    (hminImpl : ¬ Exceptional (G (EffectiveFormImpl.effectiveForm_3 G m)) (x ∘ ringHomSubtypeEq)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ ringHomSubtypeEq) = E.y := hτ
  have hfam : ∀ l, AlgOfSize (EffectiveFormImpl.effectiveForm_4 G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have hNeInProof : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, hH0, boundedDegree_138, hHEqSpan⟩ := valuationCondition_92 E (EffectiveFormImpl.effectiveForm_4 G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ ringHomSubtypeEq)
    (rename Sum.inr A) hτ' hfam (Bounded.rename Sum.inr hA) hNeInProof
  have hzeroImpl : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : EffectiveFormImpl.effectiveForm_4 G m ≤ EffectiveFormImpl.effectiveForm_3 G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDetEqBy : G (EffectiveFormImpl.effectiveForm_4 G m) ≤ G (EffectiveFormImpl.effectiveForm_3 G m) := filterInProof_55.1 hle
  exact hminImpl ⟨H, hH0, boundedDegree_138.mono hDetEqBy, hHEqSpan F (Sum.elim x b) hspec hzeroImpl⟩

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
