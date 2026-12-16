import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace hformRec

theorem algOfSize {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem famInProof_5 {d : ℕ} (X : LocMeasureCondition d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.FamImpl g e) : X.FamImpl g' e :=
  ⟨h.1.trans hg, fun i => algOfSize hg (h.2 i)⟩

theorem aevalIdentity_40 {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ isUnitGtElim e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  apply h0
  have : isUnitGtElim e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact hNeInProof l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : MatrixTranslateIsSymmPhaseCases G) (s d L m j : ℕ) (X : LocMeasureCondition d)
    (hy : X.FamImpl s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.FamImpl (G^[k] s) e →
      ∀ f ∈ isUnitGtElim e, f ≠ 0 →
      (∀ a, X.IsFormImpl m (X.y a ^ j * f)) →
        ∃ b ∈ isUnitGtElim e, b ≠ 0 ∧ AlgOfSize (G^[s] s) X.τ b ∧ X.CharZeroIsHomogeneousCondition L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := aevalIdentity_40 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 hform
    by_cases hA : ∃ l, ¬ X.CharZeroIsHomogeneousCondition L m j (e l)
    · have hst : s ≤ G^[k] s := hG.bLePow k s
      obtain ⟨e', heImpl, hsub, hspanImpl⟩ :=
        hS (G^[k] s) d L m j N X e (famInProof_5 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.FamImpl (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, hb0Impl, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hspanImpl f hf hform) h0 hform
      refine ⟨b, ?_, hb0Impl, hbs, hba⟩
      have hle : isUnitGtElim e' ≤ isUnitGtElim e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := aevalIdentity_40 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        algOfSize (hG.powLeSize (by omega) le_rfl) (he.2 l), hA l⟩

end hformRec

theorem hformRec : ModelConditionCondition_13 := by
  intro G G' hJImpl hS s d L m j N X e hy he hL hs f hf h0 hform
  obtain ⟨b, hb, hb0Impl, hbs, hba⟩ :=
    hformRec.rec hJImpl.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 hform
  refine ⟨b, hb, hb0Impl, hformRec.algOfSize ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := hJImpl.1.bLePow 99 s
  exact (hJImpl.1.powLeSize h1 le_rfl).trans (hJImpl.2 s)

end Arithmetic.MilnorWood.TupleHeightInequality
