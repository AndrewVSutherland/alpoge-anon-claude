module
public import P.SmallPlaneModels.BranchClasses.BranchCore
public import P.SmallPlaneModels.BranchClasses.FinInf

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace PadicValNatData

variable (t : PadicValNatData s φ R) (c : LinesBranchData s φ) (b : CoreBranchComputableGtBranchData s R)

theorem polynomialMapMapEq {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.toFunAdditive f).toFunAdditive g = t.toFunAdditive (g.comp f) := by
  cases t
  simp only [toFunAdditive, NumData.hIdentity, RingHom.comp_apply]

theorem pivotIdentity (i : φ) : (t.cardLeN c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).matrixInProof_601).insert _

theorem monicCoreEq (f : R →+* S) (i : φ) : (t.toFunAdditive f).cardLeN c (b.toFunAdditive f) i = f '' t.cardLeN c b i := by
  simp only [cardLeN, toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, NumData.matrixIdentity_765, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem subringEqP_2 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : PadicValNatData s φ A, t'.toFunAdditive A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).matrixInProof_74) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).matrixInProof_601).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' tableNumData using fun i η => NumData.subtypeEqQ (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [toFunAdditive, tableNumData, Subring.coe_subtype]

variable {t c b}

theorem LeadingDenominatorCondition.map (hb : b.LeadingDenominatorCondition) (h : t.LeadingDenominatorCondition c b) (f : R →+* S) :
    (t.toFunAdditive f).LeadingDenominatorCondition c (b.toFunAdditive f) := by
  intro i η hη
  have := (h i η hη).map (s.valuePos_43 η) (CoreBranchComputableGtBranchData.fieldIdentity_6 hb.branch _ η) f
  rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity] at this
  exact this

theorem LeadingDenominatorCondition.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f) (hb : b.LeadingDenominatorCondition)
    (h : ∀ o, (t.toFunAdditive (f o)).LeadingDenominatorCondition c (b.toFunAdditive (f o))) : t.LeadingDenominatorCondition c b := by
  intro i η hη
  refine NumData.MonicEqnRangeNumData.polynomialMonic hf (s.valuePos_43 η) (CoreBranchComputableGtBranchData.fieldIdentity_6 hb.branch _ η) fun o => ?_
  rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity]
  exact h o i η hη

end PadicValNatData

namespace BaseClassesClassesData

variable (t : BaseClassesClassesData s φ R) (c : PivotLineConeClassesData s φ)

theorem polynomialMapMapEq {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.toFunAdditive f).toFunAdditive g = t.toFunAdditive (g.comp f) := by
  cases t
  simp only [toFunAdditive, CoreBranchComputableGtBranchData.polynomialMapMapEq, PadicValNatData.polynomialMapMapEq, RingHom.comp_apply]

theorem pivotIdentity (i : φ) : (t.cardLeN c i).Finite := by
  exact ((t.classes.pivotIdentity c.toLinesBranchData t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem monicCoreEq (f : R →+* S) (i : φ) : (t.toFunAdditive f).cardLeN c i = f '' t.cardLeN c i := by
  simp only [cardLeN, Set.image_union, ← Set.range_comp]
  rw [show (t.toFunAdditive f).classes = t.classes.toFunAdditive f from rfl, show (t.toFunAdditive f).base = t.base.toFunAdditive f from rfl,
    PadicValNatData.monicCoreEq]
  rfl

theorem finInfIdentity_3 (f : R →+* S) (i : φ) : (t.toFunAdditive f).finInf c i = f (t.finInf c i) := by
  simp only [finInf, toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, map_mul, map_pow]

theorem subringEqP_2 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : BaseClassesClassesData s φ A, t'.toFunAdditive A.subtype = t := by
  obtain ⟨subringInProof_16, insertOnePoint, hb⟩ := t.base.subringEqP_2
  obtain ⟨ZcImpl, hZc, hc⟩ := t.classes.subringEqP_2
  refine ⟨subringInProof_16 ∪ ZcImpl ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((insertOnePoint.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [toFunAdditive, hb', hc', Subring.coe_subtype]

variable {t c}

theorem LeadingDenominatorCondition.isUnitFinInf (h : t.LeadingDenominatorCondition c) (i : φ) : IsUnit (t.finInf c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.hMulEqOne).mul ((IsUnit.of_mul_eq_one_right _ h.base.hComputableGtEqOne).pow _)

theorem LeadingDenominatorCondition.map (h : t.LeadingDenominatorCondition c) (f : R →+* S) : (t.toFunAdditive f).LeadingDenominatorCondition c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [toFunAdditive, PadicValNatData.toFunAdditive, h.hClassesEqOne, map_one]
  · simp only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, ← map_mul, ← map_pow, h.hClassesEqBase]
  · simp only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, ← map_pow, h.hLe_32 i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, NumData.toFunAdditive, coeff_map] using this

theorem LeadingDenominatorCondition.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f) (h : ∀ o, (t.toFunAdditive (f o)).LeadingDenominatorCondition c) : t.LeadingDenominatorCondition c := by
  have hb : t.base.LeadingDenominatorCondition := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.polynomialMonic hf fun o => (h o).base
  refine ⟨hb, PadicValNatData.LeadingDenominatorCondition.polynomialMonic hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).hClassesEqOne i
    simp only [toFunAdditive, PadicValNatData.toFunAdditive] at this
    rw [this, map_one]
  · have := (h o).hClassesEqBase i a
    simp only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).hLe_32 i j hj hj'
    simp only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, NumData.toFunAdditive, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end BaseClassesClassesData

end Arithmetic.CurveReduction
