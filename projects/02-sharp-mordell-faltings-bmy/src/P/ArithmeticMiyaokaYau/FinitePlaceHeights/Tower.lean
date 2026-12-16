import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace towerIsAlgebraic

variable {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier]

theorem injectiveInf (T : Ext E) : Function.Injective T.inf := by
  intro v w h
  apply InfinitePlace.ext
  intro a
  rw [← T.inf_eq v a, ← T.inf_eq w a, h]

theorem injectiveFin (T : Ext E) : Function.Injective T.fin := by
  intro v w h
  apply Subtype.ext
  apply AbsoluteValue.ext
  intro a
  have h1 := T.evalEqZero_10 v a
  have h2 := T.evalEqZero_10 w a
  rw [h] at h1
  exact h1.symm.trans h2

theorem infNeFin (T : Ext E) (v : InfinitePlace E) (w : FinitePlace E) : T.inf v ≠ T.fin w := by
  intro h
  have h1 := T.inf_eq v ((2 : ℕ) : E)
  have h2 := T.evalEqZero_10 w ((2 : ℕ) : E)
  rw [h, h2, InfinitePlace.map_natCast] at h1
  have hna : IsNonarchimedean (fun x : E => w x) := fun a b => FinitePlace.add_le w a b
  have h3 : w ((2 : ℕ) : E) ≤ 1 :=
    hna.apply_natCast_le_one (n := 2) (by simp) (map_one w)
  rw [h1] at h3
  norm_num at h3

theorem towerImpl : IsScalarTower ℚ E AlgebraicClosureCarrier :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem isAlgebraicInProof_53 : Algebra.IsAlgebraic E AlgebraicClosureCarrier := by
  have := towerImpl (E := E)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) E

end towerIsAlgebraic

open towerIsAlgebraic in
theorem towerIsAlgebraic : ArithmeticCondition_43 := by
  intro E _ _ _
  have := towerImpl (E := E)
  have := isAlgebraicInProof_53 (E := E)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T φ ψ
    refine ⟨fun u => if h : ∃ v, T.inf v = u then φ h.choose
      else if h' : ∃ v, T.fin v = u then ψ h'.choose else 0, ?_, ?_⟩
    · intro v
      have h : ∃ w, T.inf w = T.inf v := ⟨v, rfl⟩
      simp only [dif_pos h]
      rw [injectiveInf T h.choose_spec]
    · intro v
      have hn : ¬ ∃ w, T.inf w = T.fin v := fun ⟨w, hw⟩ => infNeFin T w v hw
      have h : ∃ w, T.fin w = T.fin v := ⟨v, rfl⟩
      simp only [dif_neg hn, dif_pos h]
      rw [injectiveFin T h.choose_spec]
  · intro Z
    have : IsAlgClosure E AlgebraicClosureCarrier := ⟨inferInstance, inferInstance⟩
    let L := IntermediateField.adjoin E (Z : Set AlgebraicClosureCarrier)
    have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
    have : NumberField L := NumberField.of_module_finite E L
    refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      exact ⟨algebraMap E L c, (IsScalarTower.algebraMap_apply E L AlgebraicClosureCarrier c).symm⟩
    · intro a ha
      exact ⟨⟨a, IntermediateField.subset_adjoin E _ ha⟩, rfl⟩
  · intro a ha
    have : IsAlgClosure E AlgebraicClosureCarrier := ⟨inferInstance, inferInstance⟩
    have hfix := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E AlgebraicClosureCarrier)
    rw [IntermediateField.fixingSubgroup_bot] at hfix
    have hmem : a ∈ IntermediateField.fixedField (⊤ : Subgroup (AlgebraicClosureCarrier ≃ₐ[E] AlgebraicClosureCarrier)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => ha γ
    rw [hfix, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  · unfold valuationLtOne_5
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero E
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  · intro n hn
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpos : ∀ v : FinitePlace E, 0 < v n := fun v => FinitePlace.pos_iff.mpr hn'
    have hfsImpl := FinitePlace.hasFiniteMulSupport hn'
    constructor
    · apply Set.Finite.subset hfsImpl
      intro v hvImpl
      simp only [Function.mem_support, Function.mem_mulSupport] at hvImpl ⊢
      intro h1
      apply hvImpl
      rw [h1, Real.log_one]
    · rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hn']
      have hnorm : Algebra.norm ℚ (n : E) = (n : ℚ) ^ finrank ℚ E := by
        rw [show (n : E) = algebraMap ℚ E n by simp, Algebra.norm_algebraMap]
      rw [hnorm]
      push_cast
      rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

end Arithmetic.Parshin.PluricanonicalDegree
