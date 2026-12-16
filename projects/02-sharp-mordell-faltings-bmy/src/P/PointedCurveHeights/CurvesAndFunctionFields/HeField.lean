import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace PerfectFieldSmoothCurveCondition

theorem comapAtTop {k K : Type} [Field k] [Field K] [Algebra k K] (h : TranscendentalFiniteDimensional k K)
    (P : ValuationSubring K) (hP : P ∈ maximalIdealEqLog k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra hNeInProof
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ hNeInProof)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem sIdentity_3 {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra hNeInProof
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle hNeInProof))

end PerfectFieldSmoothCurveCondition

theorem heField : BirationalCMFieldPropertiesCondition_6 := by
  intro hPl errInProof_14 midInProof_2 indepInProof_39 toSInProof F _ _ C
  obtain ⟨e, he⟩ := toSInProof F C
  obtain ⟨valuationAlgebraMap_6, e', heImpl⟩ := indepInProof_39 F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field valuationAlgebraMap_6
  have hNeInProof : ∀ x : C.Point, (e x).1 ≠ ⊤ := fun x => PerfectFieldSmoothCurveCondition.comapAtTop valuationAlgebraMap_6 _ (e x).2
  have hOverBound : ∀ (x : C.Point) (f : C.field), f ∈ (e x).1 ↔ f ∈ localRing x.valuationLtOne_4 := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (errInProof_14 F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (hNeInProof x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (hOverBound x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (errInProof_14 F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := hOverBound (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.valuationLtOne_4 with hydef
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((heImpl y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (heImpl y).2 (hy ▸ hNeInProof x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, hsecImpl, -⟩ := midInProof_2 F C.X C.hom U hgU
    have valuationWithZero_4 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((hOverBound x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (PerfectFieldSmoothCurveCondition.sIdentity_3 P _ (hNeInProof x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (hOverBound x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ specialisesLeLogHeight U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [hsecImpl]
      constructor
      · intro hf P hP hAevalEqPow
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (valuationWithZero_4 P hP).1 hAevalEqPow
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (heImpl (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (heImpl z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((valuationWithZero_4 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := specialisesLeLogHeight U
        mul_mem' := fun {a b} ha hb =>
          (hsecImpl _).2 fun z hz => mul_mem ((hsecImpl a).1 ha z hz) ((hsecImpl b).1 hb z hz)
        one_mem' := (hsecImpl _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (hsecImpl _).2 fun z hz => add_mem ((hsecImpl a).1 ha z hz) ((hsecImpl b).1 hb z hz)
        zero_mem' := (hsecImpl _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have hsetImpl : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold regularOff
    rw [hsetImpl, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end Arithmetic.SmoothCurve
