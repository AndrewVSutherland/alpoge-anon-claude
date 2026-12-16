module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Arithmetic.V.EffectiveForm

private theorem injectiveMemT {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem IsAnchorFamily.injectiveMono_3 {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : IsAnchorFamily g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : IsAnchorFamily b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem AnchorDistHeightLE.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : AnchorDistHeightLE b T p) (f : Fin n → Fin m) : AnchorDistHeightLE b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem hGGLeRfl : LiftCollinearConditionCondition_3 := by
  intro G G' hGG' hMvPolynomialGt hLogBound_36 hGG_7 hPolynomialMembership g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have hHGGIdentity_2 : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have hHGG_10 : g ≤ G (G g) := (hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 _).le
  rcases hPolynomialMembership g S p hS hp hp3 with valuationAlgebraMap_5 | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (valuationAlgebraMap_5 z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, hwS⟩ := injectiveMemT (not_le.1 h4)
  have hRangeEqBy_32 : AnchorDistHeightLE (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (hwS j) i
  refine Or.inr fun z hz i => ?_
  by_cases hZMembership_4 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, hZMembership_4⟩ i).mono hb
  have hon : RationalDistHeightLE (G (G g)) z (p (e 0)) ∧ RationalDistHeightLE (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := hLogBound_36 (G g) S hS a b c hab (p ∘ f) w
        (hp.injectiveMono_3 f (fun k => he _) (hG.valuationStrictBound_2 g).le) hw hwS (hRangeEqBy_32.comp f) z ⟨hz, hZMembership_4⟩
      exact ⟨h 0, h 1⟩
    · have h := hGG_7 (G g) S hS c r hr (p ∘ e) w (hp.injectiveMono_3 e he (hG.valuationStrictBound_2 g).le) hw hwS
        (hRangeEqBy_32.comp e) z ⟨hz, hZMembership_4⟩
      exact ⟨h 0, h 1⟩
  have hNeInProof : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (hMvPolynomialGt (G (G g)) _ _ z (p i) hNeInProof ((hp.2.2 _ _).mono hHGG_10) hon.1 hon.2
    ((hp.2.2 _ _).mono hHGG_10) ((hp.2.2 _ _).mono hHGG_10) ⟨t, by rw [dist_eq_norm, ht]⟩).mono hHGGIdentity_2

theorem impInProof_16 : LiftCollinearConditionCondition :=
  fun G G' hL hMvPolynomialGt hLogBound_36 hGG_7 hPolynomialMembership g S p hS hp hp3 =>
    (hGGLeRfl G G' hL hMvPolynomialGt hLogBound_36 hGG_7 hPolynomialMembership g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end Corollaries.EffectiveNumberFieldBounds
