import P.SiegelModularVarieties.LieNormalizers.TU

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixTopCondition
open Set

theorem isAlgebraicIff_4 (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev polynomialEqMatrix (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem closureIffIsAlgebraic {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (polynomialEqMatrix K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [isAlgebraicIff_4, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem isAlgebraicAdjoin_3 {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem eRkIdentity_3 (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem eRkIdentity_2 (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (polynomialEqMatrix K).eRk (S ∪ T) = (polynomialEqMatrix K).eRk S + (polynomialEqMatrix (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (polynomialEqMatrix K).closure (S ∪ T) ↔ e ∈ (polynomialEqMatrix (K ⊔ Subfield.closure S)).closure T := by
      rw [closureIffIsAlgebraic, closureIffIsAlgebraic, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (polynomialEqMatrix K).closure (S ∪ T)
    · rw [eRkIdentity_3 _ h, eRkIdentity_3 _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem eRkBound {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (polynomialEqMatrix L).eRk T ≤ (polynomialEqMatrix K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (polynomialEqMatrix K).closure T
    · rwa [eRkIdentity_3 _ h, eRkIdentity_3 _ (closureIffIsAlgebraic.2 (isAlgebraicAdjoin_3 (sup_le_sup_right hL _) (closureIffIsAlgebraic.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem eRkIffIsAlgebraic {K : Subfield ℂ} {T : Set ℂ} : (polynomialEqMatrix K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [closureIffIsAlgebraic, Subfield.closure_empty, sup_bot_eq]

theorem algebraicIndependentGt_16 {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (polynomialEqMatrix K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def rtImpl {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem finiteRangeSubset (x : κ → ℂ) : (rtImpl x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem eRkIdentity {c₀ : κ} (h : x c₀ ≠ 0) : (polynomialEqMatrix K).eRk (rtImpl x) = (polynomialEqMatrix K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((polynomialEqMatrix K).eRk_mono ?_).trans_eq ((polynomialEqMatrix K).eRk_closure_eq _))
    ((polynomialEqMatrix K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [closureIffIsAlgebraic, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem submoduleIdentity_23 (hx : x ≠ 0) : (finrankLeMinpoly K x : ℕ∞) = (polynomialEqMatrix K).eRk (rtImpl x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((polynomialEqMatrix K).eRk_le_encard _).trans_lt (finiteRangeSubset x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (algebraicIndependentGt_16 K (fun c => x c / x c₀) N).1 (hN.trans (eRkIdentity K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((algebraicIndependentGt_16 K (fun a => x a / x c) n).2 hj).trans
    ((polynomialEqMatrix K).eRk_mono (show _ ⊆ rtImpl x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem castInjectiveSubmoduleIdentity : ratFuncAlgebraicClosure := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← algebraicIndependentGt_16 K fun c => x c / x c₀, ← eRkIdentity K h, ← submoduleIdentity_23 K hx, Nat.cast_le]
  · simp only [Nat.cast_add, submoduleIdentity_23 _ hx, submoduleIdentity_23 _ hy]
    exact (eRkIdentity_2 K _ (finiteRangeSubset y)).symm.trans (union_comm _ _ ▸ eRkIdentity_2 K _ (finiteRangeSubset x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), submoduleIdentity_23 _ hy, eRkIffIsAlgebraic]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : finrankLeMinpoly L x ≤ finrankLeMinpoly K x := Nat.cast_le.1 ((submoduleIdentity_23 L hx).trans_le ((eRkBound hL (finiteRangeSubset x)).trans_eq (submoduleIdentity_23 K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((submoduleIdentity_23 K hx).trans_le (le_trans ?_ (submoduleIdentity_23 L hx).ge)))⟩
    have e := eRkIdentity_2 K L (finiteRangeSubset x)
    rw [eRkIffIsAlgebraic.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((polynomialEqMatrix K).eRk_mono subset_union_right).trans_eq e

end OptimalSubvarieties.MatrixTopCondition
