module

public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def indicatorSubmodule {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem mulMemSubmodule_23 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {f g : X → K} (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) :
    f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 mul) h

theorem isSetRingIndicatorSubmodule {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (indicatorSubmodule S) := by
  classical
  refine ⟨?_, fun E F hE hF => ?_, fun E F hE hF => ?_⟩
  · simp only [indicatorSubmodule, Set.mem_setOf_eq, Set.indicator_empty]
    exact zero_mem _
  · have h : (E ∪ F).indicator (1 : X → K) =
        E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [indicatorSubmodule, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem (add_mem hE hF) (mulMemSubmodule_23 mul hE hF)
  · have h : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [indicatorSubmodule, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem hE (mulMemSubmodule_23 mul hE hF)

variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem submoduleSpanInduction_5 {S : Set (X → K)} (simp : ∀ f ∈ S, MeasurableSetRangeCountableCellData f)
    (sh : ∀ f ∈ S, LocSubmoduleCondition_2 (addIdentity_57 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : MeasurableSetRangeCountableCellData f ∧ LocSubmoduleCondition_2 (addIdentity_57 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h : addIdentity_57 C (0 : X → K) = 0 := by
      simpa using cellEq (C := C) (0 : K) (MeasurableSetRangeCountableCellData.const (X := X) (0 : K))
    exact ⟨.const 0, h ▸ LocSubmoduleCondition_2.aevalIff⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.map₂ hg.1 (· + ·), (addIdentity_89 hf.1 hg.1).symm ▸ hf.2.add hg.2⟩
  | smul a f _ hf => exact ⟨hf.1.map (a * ·), (cellEq a hf.1).symm ▸ hf.2.smul a⟩

theorem submoduleSpanInProof_10 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, MeasurableSetRangeCountableCellData f) (sh : ∀ f ∈ S, LocSubmoduleCondition_2 (addIdentity_57 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (indicatorSubmodule S)] r) {g : Y → K} (hg : MeasurableSetRangeCountableCellData g) :
    LocSubmoduleCondition_2 (addIdentity_57 C (g ∘ r)) x y c := by
  refine measurableSpaceGenerateFrom (isSetRingIndicatorSubmodule mul) ?_ (fun E hE => ?_)
    (fun E hE => (submoduleSpanInduction_5 simp sh hE).2) (hg.logLeFinrank.mono (Set.range_comp_subset_range r g))
    fun k => hr (hg.measurableGtENNReal k)
  · simp only [indicatorSubmodule, Set.mem_setOf_eq, Set.indicator_univ]
    exact Submodule.subset_span one
  · convert (submoduleSpanInduction_5 simp sh hE).1.measurableGtENNReal 1 using 1
    ext a; by_cases ha : a ∈ E <;> simp [ha]

theorem measurableGenerateFrom {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) :
    Measurable[.generateFrom (indicatorSubmodule S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem unitsInvEqOfMulEqOneRightGt {f : X → Kˣ} (hf : MeasurableSetRangeCountableCellData f) {u : (mvPolynomialMatrix M)ˣ} (hu : u.1 = addIdentity_57 C fun a => f a) :
    u⁻¹.1 = addIdentity_57 C fun a => ((f a)⁻¹ : Kˣ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [hu, ← addIdentityIdentity (hf.map Units.val) (hf.map fun k : Kˣ => ((k⁻¹ : Kˣ) : K))]
    exact (congrArg (addIdentity_57 C) (funext fun a => (f a).mul_inv)).trans addIdentityEqOne

theorem measurableInProof_13 (p D : ℕ) : Measurable (coeffFinsuppMeasurableId p D) := (measurable_id.mul_const _).floor

theorem coeffFinsuppMeasurable (p D : ℕ) : MeasurableSetRangeCountableCellData (coeffFinsuppMeasurableId p D) := .coeffFinsupp (measurableInProof_13 p D)

theorem powEqAdd_4 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    coeffFinsuppMeasurableId p D (a + 1 / (p : ℝ) ^ D) = coeffFinsuppMeasurableId p D a + 1 := by
  unfold coeffFinsuppMeasurableId
  rw [add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def polynomialIdentity (p D : ℕ) (a : ℝ) : ℝ := a - coeffFinsuppMeasurableId p D a * (1 / (p : ℝ) ^ D)

theorem measurablePolynomialIdentity (p D : ℕ) : Measurable (polynomialIdentity p D) :=
  measurable_id.sub
    (((measurable_of_countable ((↑) : ℤ → ℝ)).comp (measurableInProof_13 p D)).mul_const _)

theorem periodicPolynomialIdentity (p D : ℕ) : Function.Periodic (polynomialIdentity p D) (1 / (p : ℝ) ^ D) := fun a => by
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · simp only [polynomialIdentity, powEqAdd_4 hp]
    push_cast
    ring

theorem polynomialIdentityIdentity_16 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D))
    (a : ℝ) : f (polynomialIdentity p D a) = f a :=
  hf.sub_int_mul_eq _

end ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
