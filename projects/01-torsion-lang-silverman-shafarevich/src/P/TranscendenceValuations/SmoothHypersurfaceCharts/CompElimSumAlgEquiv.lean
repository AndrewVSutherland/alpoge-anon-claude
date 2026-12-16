import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.DerivativeValuationBounds.VarsMkFintype
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring

noncomputable section
open MvPolynomial Set UniformBounds Cardinal
namespace ProjectiveVarieties.K
namespace U1Impl
theorem ext {k S α β : Type} [Field k] [Field S] [Algebra k S] [Fintype α] [Fintype β] {a : α → S} {b : β → S} (ha : AlgebraicIndependent k a) (hb : AlgebraicIndependent k b)
    {r : ℕ} (h : r + Fintype.card α ≤ Fintype.card β) : ∃ c : Fin r → S, AlgebraicIndependent k (Sum.elim c a) := by
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := range a) ha.to_subtype_range
  have l := hb.cardinalMk_le_trdeg
  rw [← tb.cardinalMk_eq_trdeg, ← mk_sdiff_add_mk s, mk_range_eq _ ha.injective, mk_fintype α, mk_fintype β] at l
  obtain ⟨e⟩ := (le_def (Fin r) (t \ range a : Set S)).1 ((mk_fin r).trans_le ((add_nat_le_add_nat_iff _).1 (le_trans (by exact_mod_cast h) l)))
  refine ⟨fun j => e j, ?_⟩
  have := tb.1.comp (Sum.elim (fun j => ⟨e j, (e j).2.1⟩) fun j => ⟨a j, s ⟨j, rfl⟩⟩) (Function.Injective.sumElim (fun x y q => e.injective (Subtype.ext (congrArg Subtype.val q :)))
    (fun x y q => ha.injective (congrArg Subtype.val q)) fun x y q => (e x).2.2 ⟨y, (congrArg Subtype.val q).symm⟩)
  rwa [Sum.comp_elim] at this
variable {k E K σ : Type} [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K] {p r : ℕ} {O : ValuationSubring K}
theorem detNeAlgebraMap {u : σ → K} {i : σ} (d : IsTranscendenceBasisValuation k O u i) (P : MvPolynomial {j // j ≠ i} k) (n : P ≠ 0) : O.valuation (aeval (u ∘ Subtype.val) P) = 1 := by
  classical
  rw [← aeval_rename]
  exact d.2.2 _ (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => (mem_vars_rename _ _ m).elim fun j e => j.2 e.2
theorem comapAlgebraMap_2 : (O.comap (algebraMap E K)).valuation.IsEquiv (O.valuation.comap (algebraMap E K)) :=
  Valuation.isEquiv_of_val_le_one fun x => ((O.comap _).valuation_le_one_iff x).trans (O.valuation_le_one_iff _).symm
omit [IsScalarTower k E K] in
theorem mk (aevalLeMul : Algebra.trdeg k K = (p + r : ℕ)) {u : Fin p → E} {i : Fin p} (d : IsTranscendenceBasisValuation k (O.comap (algebraMap E K)) u i) {w : Fin r → K}
    (h : ∀ P : MvPolynomial (Fin r ⊕ {j // j ≠ i}) k, P ≠ 0 → O.valuation (aeval (Sum.elim w (algebraMap E K ∘ u ∘ Subtype.val)) P) = 1) :
    IsTranscendenceBasisValuation k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i) := by
  have l : O.valuation (Sum.elim (algebraMap E K ∘ u) w (.inl i)) < 1 := ((comapAlgebraMap_2 (E := E)).lt_one_iff_lt_one.1 d.2.1 :)
  have h' := UnreachableTacticUnusedTacticTheory.finrankBound (u := Sum.elim (algebraMap E K ∘ u) w) (i := .inl i) (Sum.elim .inr (.inl ∘ Subtype.val))
    (Sum.inr_injective.sumElim (Sum.inl_injective.comp Subtype.val_injective) fun _ _ => Sum.inr_ne_inl)
    (Sum.rec (fun j n => ⟨.inr ⟨j, fun e => n (congrArg _ e)⟩, rfl⟩) fun j _ => ⟨.inl j, rfl⟩) (by rw [Sum.comp_elim]; exact h)
  exact ⟨(UnreachableTacticUnusedTacticTheory.adjoinEqTop l h' ((map_ne_zero (algebraMap E K)).2 (d.1.1.ne_zero i))).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [aevalLeMul]), l, h'⟩
end U1Impl
open U1Impl in
theorem trdegTrdegAddEqMap : SmoothHypersurfacesProjectiveData → TrdegConditionValuationSubring := by
  intro _ k E K _ _ _ _ _ _ _ _ fg p r t1 t2 valuationSubringRatFunc_4 u i d
  have aevalLeMul : Algebra.trdeg k K = (p + r : ℕ) := by rw [← trdeg_add_eq k E, t1, t2, Nat.cast_add]
  refine ⟨?_, fun O n u' i' d' e => ?_⟩
  · obtain ⟨κ, y, tb⟩ := exists_isTranscendenceBasis' E K
    obtain ⟨e⟩ := Cardinal.eq.1 ((mk_fin r).trans (tb.cardinalMk_eq_trdeg.trans t2).symm)
    obtain ⟨O, rfl, h⟩ := ValuationHeightToolkit.comapEqMvPolynomial valuationSubringRatFunc_4 (y ∘ e) (tb.1.comp _ e.injective)
    refine ⟨O, y ∘ e, rfl, mk aevalLeMul d fun P n => ?_⟩
    have q : aeval (Sum.elim X (C ∘ u ∘ Subtype.val)) P = map (aeval (u ∘ Subtype.val) : MvPolynomial {j // j ≠ i} k →ₐ[k] E).toRingHom (sumAlgEquiv k _ _ P) := by
      clear n
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_apply]
      | add _ _ a b => simp only [map_add, a, b]
      | mul_X _ j a => cases j <;> simp [a]
    rw [aeval_sumElim, q, h]
    have v : ∀ α, (sumAlgEquiv k _ _ P).coeff α ≠ 0 → O.valuation (algebraMap E K ((map (aeval (u ∘ Subtype.val) : MvPolynomial {j // j ≠ i} k →ₐ[k] E).toRingHom (sumAlgEquiv k _ _ P)).coeff α)) = 1 := fun α c => by
      rw [coeff_map]
      exact ((comapAlgebraMap_2 (E := E)).eq_one_iff_eq_one.1 (detNeAlgebraMap d _ c) :)
    obtain ⟨α, c⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv k _ _).injective).2 n)
    refine le_antisymm (Finset.sup_le fun β m => (v β (mem_support_iff.1 (support_map_subset _ _ m))).le) ((v α c).ge.trans (Finset.le_sup_of_le (mem_support_iff.2 fun z => ?_) le_rfl))
    have := v α c
    rw [z, map_zero, map_zero] at this
    exact zero_ne_one this
  subst e
  let _ := ((algebraMap k K).codRestrict O (UnreachableTacticUnusedTacticTheory.algebraMapMemO d'.2.2)).toAlgebra
  have : IsScalarTower k O K := .of_algebraMap_eq fun _ => rfl
  have c : n = p + r := by simpa [← Nat.cast_add] using d'.1.cardinalMk_eq_trdeg.trans aevalLeMul
  have p0 := i.pos
  let a : {j // j ≠ i} → O := fun j => ⟨algebraMap E K (u j), UnreachableTacticUnusedTacticTheory.oMembership_3 d.2.1 d.2.2 j⟩
  obtain ⟨w, hw⟩ := ext (r := r) ((UnreachableTacticUnusedTacticTheory.valuationEqOne_14 (k := k) a).2 fun P n => by
      rw [show algebraMap O K ∘ a = algebraMap E K ∘ u ∘ Subtype.val from rfl, aeval_algebraMap_apply]
      exact ((comapAlgebraMap_2 (E := E)).eq_one_iff_eq_one.1 (detNeAlgebraMap d P n) :))
    ((UnreachableTacticUnusedTacticTheory.valuationEqOne_14 (k := k) fun j : {j // j ≠ i'} => ⟨u' j, UnreachableTacticUnusedTacticTheory.oMembership_3 d'.2.1 d'.2.2 j⟩).2 (detNeAlgebraMap d')) (by simp; omega)
  choose w' e using fun j => IsLocalRing.residue_surjective (w j)
  refine ⟨fun j => w' j, mk aevalLeMul d ?_⟩
  have := (UnreachableTacticUnusedTacticTheory.valuationEqOne_14 (k := k) (Sum.elim w' a)).1 (by rwa [Sum.comp_elim, show algebraMap O _ ∘ w' = w from _root_.funext e])
  rwa [Sum.comp_elim] at this
end ProjectiveVarieties.K
