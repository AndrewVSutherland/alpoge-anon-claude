module

public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
variable {K : Type} [Field K] {X : Type} [gMemIdeal : MeasurableSpace X]

structure ClosedImpl (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → P f → P g → P (f + g)
  mul : ∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, MeasurableSetRangeCountableCellData f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), MeasurableSetRangeCountableCellData f → (∀ n, MeasurableSetRangeCountableCellData (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace ClosedImpl
variable {P : (X → K) → Prop} (h : ClosedImpl P) {E F : Set X}
include h

theorem aevalIff : P 0 := by simpa using h.smul 0 1 (MeasurableSetRangeCountableCellData.const 1) h.one

theorem injectiveNotMemRange (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := MeasurableSetRangeCountableCellData.indicatorInProof (K := K) hE
  have := h.add _ _ (MeasurableSetRangeCountableCellData.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem aevalIdentity_24 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (morGt_2 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicatorInProof hE) (.indicatorInProof hF) pE morGt_2

theorem mvPolynomialNeAeval_2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (morGt_2 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.injectiveNotMemRange (hE.compl.inter hF.compl) (h.aevalIdentity_24 hE.compl hF.compl (h.injectiveNotMemRange hE pE) (h.injectiveNotMemRange hF morGt_2))

theorem indicatorInProof_2 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have measurableGtENNReal : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicatorInProof (.iUnion hE)) (fun n => .indicatorInProof (measurableGtENNReal n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.mvPolynomialNeAeval_2 (measurableGtENNReal n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem indicatorInProof {𝒢 : Set (Set X)} (gen : gMemIdeal = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have measurableGtENNReal : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.aevalIff
  | compl E hE ih => exact h.injectiveNotMemRange (measurableGtENNReal hE) ih
  | iUnion E hE ih => exact h.indicatorInProof_2 (fun n => measurableGtENNReal (hE n)) ih

theorem adjoinIntegralClosure (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : MeasurableSetRangeCountableCellData f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.aevalIff
  | insert c s hc ih =>
    have simp := MeasurableSetRangeCountableCellData.indicatorInProof (K := K) (hf.measurableGtENNReal c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.measurableGtENNReal c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : gMemIdeal = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : MeasurableSetRangeCountableCellData f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.logLeFinrank.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.adjoinIntegralClosure (fun _ => h.indicatorInProof gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end ClosedImpl

theorem ClosedImpl.allBorelSpace {P : (ℝ → K) → Prop} (h : ClosedImpl P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : MeasurableSetRangeCountableCellData f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.aevalIdentity_24 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.injectiveNotMemRange measurableSet_Ici (basic b hb))

theorem tendstoGtAtTop_27 {M : FiniteMassSubmoduleSystem.{0} K} (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : MeasurableSetRangeCountableCellData f)
    (hg : ∀ n, MeasurableSetRangeCountableCellData (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (addIdentity_57 C (g n) - addIdentity_57 C f)) atTop (𝓝 0) := by
  have := C.fin
  have measurableGtENNReal : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).measurableGtENNReal True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν measurableGtENNReal
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [subEqReal (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
