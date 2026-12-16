import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace recInProof_13

theorem algOfSize {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem famInProof_5 {n : ℕ} (X : submoduleInProof_4 n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.FamImpl g e) : X.FamImpl g' e :=
  ⟨h.1.trans hg, fun i => algOfSize hg (h.2 i)⟩

theorem huInProof_2 {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : IndexMatrixCondition g z) : IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => algOfSize hg (hw l), hgen⟩

theorem sizeBound_2 {n : ℕ} (P : SubmoduleLogEtaleCoordinatesRegData n) {g g' : ℕ} (hg : g ≤ g') (h : P.CardNatAbsCondition g) :
    P.CardNatAbsCondition g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨huInProof_2 hg h1, famInProof_5 P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, c3Impl⟩ := h4 C hC
  exact ⟨huInProof_2 hg c1, famInProof_5 C.Y hg c2, algOfSize hg c3Impl⟩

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

theorem rec {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : NumberFieldFinrankCondition_27 G) (s n L : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n)
    (hP : P.CardNatAbsCondition s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.FamImpl (G^[k] s) e →
      ∀ f ∈ isUnitGtElim e, f ≠ 0 → (∀ i, P.SmoothMatrixMembershipCondition 1 (P.y i * f)) →
        ∃ b ∈ isUnitGtElim e, b ≠ 0 ∧ AlgOfSize (G^[s] s) P.B.τ b ∧ P.CharZeroIsHomogeneousCondition L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := aevalIdentity_40 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 aevalElim_16
    by_cases hA : ∃ l, ¬ P.CharZeroIsHomogeneousCondition L (e l)
    · have hst : s ≤ G^[k] s := hG.bLePow k s
      obtain ⟨e', heImpl, hsub, hspanImpl⟩ :=
        hS (G^[k] s) n L N P e (sizeBound_2 P hst hP) he (hs.trans hst) hA
      have he'' : P.B.FamImpl (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, hb0Impl, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hspanImpl f hf aevalElim_16) h0 aevalElim_16
      refine ⟨b, ?_, hb0Impl, hbs, hba⟩
      have hle : isUnitGtElim e' ≤ isUnitGtElim e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := aevalIdentity_40 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        algOfSize (hG.powLeSize (by omega) le_rfl) (he.2 l), hA l⟩

end recInProof_13

theorem recInProof_13 : LogConditionLiftCondition_4 := by
  intro G G' hJImpl hS s n L N P e hP he hL f hf h0 aevalElim_16
  obtain ⟨b, hb, hb0Impl, hbs, hba⟩ :=
    recInProof_13.rec hJImpl.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 aevalElim_16
  refine ⟨b, hb, hb0Impl, recInProof_13.algOfSize ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := hJImpl.1.bLePow 99 s
  exact (hJImpl.1.powLeSize h1 le_rfl).trans (hJImpl.2 s)

end Arithmetic.MilnorWood.Cone
