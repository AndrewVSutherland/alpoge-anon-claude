import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
set_option autoImplicit false

noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Metric

section locallyCompactSpaceInProof_2
variable (D : Dt)

theorem isUnitDet_20 {g : FlipCondition D.n ℝ} (hg : g ∈ subgroupInProof_4 D) : IsUnit g.det := by
  have h : g ∈ {g : FlipCondition D.n ℝ | StarCastGtCondition D g} := connectedComponentIn_subset {g : FlipCondition D.n ℝ | StarCastGtCondition D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem subgroupMembership_6 : (1 : FlipCondition D.n ℝ) ∈ subgroupInProof_4 D := by
  apply mem_connectedComponentIn
  show StarCastGtCondition D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev SubgroupCarrier : Type := {g : FlipCondition D.n ℝ // g ∈ subgroupInProof_4 D}

variable [hG : Fact IsHomogeneousAevalCondition]
include hG

theorem isClosedSubgroup : IsClosed (subgroupInProof_4 D) := (hG.out D).1

theorem subgroupMembership_8 {g : FlipCondition D.n ℝ} (hg : g ∈ subgroupInProof_4 D) : g⁻¹ ∈ subgroupInProof_4 D := ((hG.out D).2.2.1 g hg).2.1

theorem mulMemSubgroup_6 {g h : FlipCondition D.n ℝ} (hg : g ∈ subgroupInProof_4 D) (hh : h ∈ subgroupInProof_4 D) : g * h ∈ subgroupInProof_4 D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance instSubgroupCarrier : Group (SubgroupCarrier D) where
  mul a b := ⟨a.1 * b.1, mulMemSubgroup_6 D a.2 b.2⟩
  one := ⟨1, subgroupMembership_6 D⟩
  inv a := ⟨a.1⁻¹, subgroupMembership_8 D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (isUnitDet_20 D a.2))

instance instIsTopologicalGroupSubgroup : IsTopologicalGroup (SubgroupCarrier D) where
  continuous_mul := by
    show Continuous fun p : SubgroupCarrier D × SubgroupCarrier D => (⟨p.1.1 * p.2.1, mulMemSubgroup_6 D p.1.2 p.2.2⟩ : SubgroupCarrier D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : SubgroupCarrier D => (⟨a.1⁻¹, subgroupMembership_8 D a.2⟩ : SubgroupCarrier D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : SubgroupCarrier D, a.1.det ≠ 0 := fun a => (isUnitDet_20 D a.2).ne_zero
    have he : (fun a : SubgroupCarrier D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance instLocallyCompactSpaceSubgroup : LocallyCompactSpace (SubgroupCarrier D) := by
  haveI : LocallyCompactSpace (FlipCondition D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (isClosedSubgroup D).locallyCompactSpace

theorem existsSubgroupCondition : ∃ ν, SubgroupCondition_3 D ν := by
  letI : MeasurableSpace (SubgroupCarrier D) := borel _
  haveI : BorelSpace (SubgroupCarrier D) := ⟨rfl⟩
  let μ : Measure (SubgroupCarrier D) := Measure.haar
  let f : SubgroupCarrier D → submoduleInProof_4 D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hDLtQ : Continuous fun g : submoduleInProof_4 D.n => derivLogDeriv D D.y₀ (of g *ᵥ D.y₀) := by
    have hvImpl : Continuous fun g : submoduleInProof_4 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact hvImpl.dotProduct (continuous_const.matrix_mulVec hvImpl)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((subgroupInProof_4 D)ᶜ : Set (submoduleInProof_4 D.n)) := (isClosedSubgroup D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (submoduleInProof_4 D.n) (submoduleInProof_4 D.n) _ _ fun g : submoduleInProof_4 D.n => (h * of g : FlipCondition D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := submoduleInProof_4 D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : SubgroupCarrier D => (⟨h, hh⟩ : SubgroupCarrier D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : SubgroupCarrier D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : submoduleInProof_4 D.n | derivLogDeriv D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le hDLtQ continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : SubgroupCarrier D | derivLogDeriv D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (hDLtQ.comp hfc) continuous_const
      have h1 : (1 : SubgroupCarrier D) ∈ {a : SubgroupCarrier D | derivLogDeriv D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show derivLogDeriv D D.y₀ ((1 : FlipCondition D.n ℝ) *ᵥ D.y₀) < r
        simpa [derivLogDeriv, instValuationSubringMax] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : derivLogDeriv D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show derivLogDeriv D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (isClosedSubgroup D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : submoduleInProof_4 D.n | derivLogDeriv D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ subgroupInProof_4 D | derivLogDeriv D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end locallyCompactSpaceInProof_2

theorem haveIInProof_2 : SubmoduleAlgCondition := by
  intro hG D
  haveI : Fact IsHomogeneousAevalCondition := ⟨hG⟩
  exact existsSubgroupCondition D

end PureShimura.InvariantKernel
