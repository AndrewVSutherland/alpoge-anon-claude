module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L] {x : L2Filtration L}

theorem stepIocEq {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integratedDegree χ (ofLatticeElement S) = χ S := by
  have e1 : EqOn (fun a => χ ((ofLatticeElement S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [stepEqBot_2, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((ofLatticeElement S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [stepEqTop S ha, sub_self]
  rw [integratedDegree, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem ioiDegIdentity {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : L2Filtration L) :
    integratedDegree χ (mapRankPreserving f hvImpl ht x) = integratedDegree (fun S => χ (f S)) x := by
  simp only [integratedDegree, stepIdentity_2, ht]

theorem rangeStep_6 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (mapRankPreserving f hvImpl ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (stepIdentity_2 f hvImpl ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem measurableGtStep_4 (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOnGtStep_3 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (measurableGtStep_4 hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem integrableOnGtStep_4 {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := existsHxStep hx
  exact (integrableOnGtStep_3 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem integrableOnGtStep_2 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := existsHxStep hx
  exact (integrableOnGtStep_3 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem ioiDegIdentity_9 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S + ψ S) x = integratedDegree χ x + integratedDegree ψ x := by
  simp only [integratedDegree, add_sub_add_comm]
  rw [integral_add (integrableOnGtStep_4 hx h₀) (integrableOnGtStep_4 hx h₀'),
    integral_add (integrableOnGtStep_2 hx χ) (integrableOnGtStep_2 hx ψ)]
  ring

theorem ioiDegIdentity_2 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S - ψ S) x = integratedDegree χ x - integratedDegree ψ x := by
  rw [eq_sub_iff_add_eq, ← ioiDegIdentity_9 hx (by simp [h₀, h₀']) h₀']
  simp

theorem ioiDegIdentity_3 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integratedDegree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedDegree (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integratedDegree]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact ioiDegIdentity_9 hx (h₀ i) (by simp [h₀])

theorem ioiDegEqStep {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    integratedDegree χ x = ∫ a, χ (x.step a) := by
  simp only [integratedDegree, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrableOnGtStep_2 hx χ)
    (integrableOnGtStep_4 hx h₀)

theorem ioiDegBound_2 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedDegree χ x ≤ integratedDegree ψ x := by
  simp only [integratedDegree, ← h₁]
  exact add_le_add
    (setIntegral_mono (integrableOnGtStep_4 hx h₀) (integrableOnGtStep_4 hx h₀') le)
    (setIntegral_mono (integrableOnGtStep_2 hx χ) (h₁ ▸ integrableOnGtStep_2 hx ψ)
      fun a => sub_le_sub_right (le a) _)

end L2Filtration
end ArithmeticProofFramework
