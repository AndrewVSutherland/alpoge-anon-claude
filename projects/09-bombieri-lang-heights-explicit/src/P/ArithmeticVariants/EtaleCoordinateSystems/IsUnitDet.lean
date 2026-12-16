module
public import P.EffectiveVojtaInequality.SizeCalculusRules.ArithmeticEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace AppSubMatrixDistribSMulData

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, logHeightLeFinrank⟩

theorem isAlgebraicIntermediateField {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, logHeightLeFinrank⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have hmapImpl : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact logHeightLeFinrank
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (hmapImpl.trans (map_zero _).symm))

theorem cardBound_195 {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {z : ι → K} (hz : AlgebraicIndependent ℚ z)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z i)) : Fintype.card ι ≤ Fintype.card τ := by
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid ℚ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have hle := (AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hz.injective.encard_range] at hle
  have hle' := hle.trans ((AlgebraicIndependent.matroid ℚ K).eRk_le_encard _)
  rw [hy.injective.encard_range, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at hle'
  exact_mod_cast hle'

end AppSubMatrixDistribSMulData

open AppSubMatrixDistribSMulData in
theorem isUnitDet_8 : DerivationConditionCondition := by
  intro G hG E g τ' _ y' x hcard hfam hx
  obtain ⟨hτ, hτ', hy'⟩ := hfam
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact algOfSize (Nat.le_succ g) hx
    · exact algOfSize (Nat.le_succ g) (hy' i)
  · intro hind
    have h := cardBound_195 E.indep hind (by
      rintro (_ | i)
      · exact isAlgebraicIntermediateField E.indep hx
      · exact isAlgebraicIntermediateField E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end Arithmetic.V.EffectiveForm.SizeCalculus
