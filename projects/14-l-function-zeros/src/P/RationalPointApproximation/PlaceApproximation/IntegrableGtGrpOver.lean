module

public import P.RationalPointApproximation.PlaceApproximation.IsoToF

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation.OrdConnectedBddBelowTheory

open ArithmeticProofFramework

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem stepEqTop_6 {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.stepInProof_4.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.stepInProof_4.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem stepEqBot_13 {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.stepInProof_4.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.stepInProof_4.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem measurableSetStep (y : L2Filtration 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.stepInProof_4.anti hc.1
  have h2 : y.step z ≤ y.step c := y.stepInProof_4.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem measurableGtStep_4 {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have hsetImpl : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [hsetImpl]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    measurableSetStep y S

theorem integrableGtGrpOver {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toLatticeSystem.X}
    (hk : v.integralIdentity k = 0) : Integrable fun β : ℝ => v.T.limUnderAtTop_2 (v.realize (y.step β)) k.pt.1 := by
  have hk0Impl : v.T.toLatticeSystem.logIndex k.pt.1 = 0 := hk
  have adjoinEqTop_4 : v.T.limUnderAtTop_2 (v.realize ⊤) k.pt.1 = 0 := by
    have h := ClosedSubmoduleSystem.cardIdentity_6 (T := v.T) (ι := Unit) k.pt.2
    rw [ClosedSubmoduleSystem.nIdentity, hk0Impl, mul_zero] at h
    rw [v.subIdentity_2]
    exact h
  have hIciInProof_2 : v.T.limUnderAtTop_2 (v.realize ⊥) k.pt.1 = 0 := by
    rw [v.subEqBot]
    exact ClosedSubmoduleSystem.subEqZero_2 k.pt.2
  obtain ⟨a, ha⟩ := stepEqTop_6 hy
  obtain ⟨b, hb⟩ := stepEqBot_13 hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.limUnderAtTop_2 (v.realize S) k.pt.1|).bddAbove
  have hmeas := measurableGtStep_4 hy fun S => v.T.limUnderAtTop_2 (v.realize S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), adjoinEqTop_4, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), hIciInProof_2, abs_zero]

end ArtinLSeries.PlaceApproximation.OrdConnectedBddBelowTheory

