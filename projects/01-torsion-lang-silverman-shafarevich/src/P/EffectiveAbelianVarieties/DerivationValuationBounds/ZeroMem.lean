module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open scoped NNReal

namespace PushLiftInjTheory

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def memFieldRange_2 (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem unfoldInjectiveEq (a : F) : memFieldRange_2 ι w (ι a) = w a := by
  unfold memFieldRange_2
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure SubfieldMaxMemFieldRangeData where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  hKMembership : ∀ x, j x ∈ K
  hEqInProof_30 : ∀ x, f (j x) = u x
  yEqZero : f 0 = 0
  isForm_6 : f 1 = 1
  isForm : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  isForm_4 : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace SubfieldMaxMemFieldRangeData

variable {j u}

instance : Preorder (SubfieldMaxMemFieldRangeData j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def valuationValueGroup (a : SubfieldMaxMemFieldRangeData j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.yEqZero
  map_one' := a.isForm_6
  map_mul' x y := a.isForm x x.2 y y.2
  map_add_le_max' x y := a.isForm_4 x x.2 y y.2

theorem memFieldRangeEq (a : SubfieldMaxMemFieldRangeData j u) (x : a.K) : a.valuationValueGroup x = a.f x := rfl

variable (j u) in
def fieldRangeMemFieldRange {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : SubfieldMaxMemFieldRangeData j u where
  K := ι.fieldRange
  f := memFieldRange_2 ι w
  hKMembership x := ι.mem_fieldRange.mpr (hj x)
  hEqInProof_30 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, unfoldInjectiveEq]
    exact hw a x ha
  yEqZero := by rw [← map_zero ι, unfoldInjectiveEq, map_zero]
  isForm_6 := by rw [← map_one ι, unfoldInjectiveEq, map_one]
  isForm x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, unfoldInjectiveEq, unfoldInjectiveEq, unfoldInjectiveEq, map_mul]
  isForm_4 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, unfoldInjectiveEq, unfoldInjectiveEq, unfoldInjectiveEq]
    exact w.map_add a b

section Chain

variable (c : Set (SubfieldMaxMemFieldRangeData j u)) (hc : IsChain (· ≤ ·) c) (hNeInProof : c.Nonempty)

open Classical in
def memFieldRange (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem unfoldSwapEq {a : SubfieldMaxMemFieldRangeData j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : memFieldRange c y = a.f y := by
  unfold memFieldRange
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem xMembership_54 {a b : SubfieldMaxMemFieldRangeData j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include hNeInProof

theorem iffToSubtypeSubfield {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := hNeInProof.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def zeroMem_2 : SubfieldMaxMemFieldRangeData j u where
  K := ⨆ a : c, a.1.K
  f := memFieldRange c
  hKMembership x := by
    obtain ⟨a, ha⟩ := hNeInProof
    exact (iffToSubtypeSubfield c hc ⟨a, ha⟩).mpr ⟨a, ha, a.hKMembership x⟩
  hEqInProof_30 x := by
    obtain ⟨a, ha⟩ := hNeInProof
    rw [unfoldSwapEq c hc ha (a.hKMembership x), a.hEqInProof_30]
  yEqZero := by
    obtain ⟨a, ha⟩ := hNeInProof
    rw [unfoldSwapEq c hc ha a.K.zero_mem, a.yEqZero]
  isForm_6 := by
    obtain ⟨a, ha⟩ := hNeInProof
    rw [unfoldSwapEq c hc ha a.K.one_mem, a.isForm_6]
  isForm x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (iffToSubtypeSubfield c hc hNeInProof).mp hx
    obtain ⟨b, hb, hyb⟩ := (iffToSubtypeSubfield c hc hNeInProof).mp hy
    obtain ⟨d, hd, hxd, distInProof_13⟩ := xMembership_54 c hc ha hb hxa hyb
    rw [unfoldSwapEq c hc hd (d.K.mul_mem hxd distInProof_13), unfoldSwapEq c hc hd hxd, unfoldSwapEq c hc hd distInProof_13]
    exact d.isForm x hxd y distInProof_13
  isForm_4 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (iffToSubtypeSubfield c hc hNeInProof).mp hx
    obtain ⟨b, hb, hyb⟩ := (iffToSubtypeSubfield c hc hNeInProof).mp hy
    obtain ⟨d, hd, hxd, distInProof_13⟩ := xMembership_54 c hc ha hb hxa hyb
    rw [unfoldSwapEq c hc hd (d.K.add_mem hxd distInProof_13), unfoldSwapEq c hc hd hxd, unfoldSwapEq c hc hd distInProof_13]
    exact d.isForm_4 x hxd y distInProof_13

theorem aLeZeroMem {a : SubfieldMaxMemFieldRangeData j u} (ha : a ∈ c) : a ≤ zeroMem_2 c hc hNeInProof :=
  ⟨fun _ hy => (iffToSubtypeSubfield c hc hNeInProof).mpr ⟨a, ha, hy⟩, fun _ hy => (unfoldSwapEq c hc ha hy).symm⟩

end Chain

theorem algebraMapIdentity_461 (k : DualDualConditionExpansionData) (a : SubfieldMaxMemFieldRangeData j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.valuationValueGroup x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.dualInProof_30 _ _ a.valuationValueGroup
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.dualInProof_9 _ _ 1 _ a.valuationValueGroup hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem aBound_30 (k : DualDualConditionExpansionData) (a : SubfieldMaxMemFieldRangeData j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := algebraMapIdentity_461 k a z
  let L := IntermediateField.adjoin a.K {z}
  have hmapImpl (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨fieldRangeMemFieldRange j u (algebraMap L ℂ) w (fun x => ⟨_, hmapImpl _ (a.hKMembership x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, hmapImpl y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (hmapImpl _ (a.hKMembership x)).symm), hw, memFieldRangeEq, a.hEqInProof_30]
  · change a.f y = memFieldRange_2 (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [unfoldInjectiveEq, hw, memFieldRangeEq]

end SubfieldMaxMemFieldRangeData

end PushLiftInjTheory

open PushLiftInjTheory in
theorem valuationCondition_34 : DualDualConditionExpansionData → ValuationCondition_22 := by
  intro k E _ j u
  have : Nonempty (SubfieldMaxMemFieldRangeData j u) :=
    ⟨SubfieldMaxMemFieldRangeData.fieldRangeMemFieldRange j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := SubfieldMaxMemFieldRangeData j u) fun c hc hNeInProof =>
    ⟨SubfieldMaxMemFieldRangeData.zeroMem_2 c hc hNeInProof, fun _ ha => SubfieldMaxMemFieldRangeData.aLeZeroMem c hc hNeInProof ha⟩
  have hallImpl (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := SubfieldMaxMemFieldRangeData.aBound_30 k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.yEqZero
           map_one' := m.isForm_6
           map_mul' := fun x y => m.isForm x (hallImpl x) y (hallImpl y)
           map_add_le_max' := fun x y => m.isForm_4 x (hallImpl x) y (hallImpl y) }, m.hEqInProof_30⟩

end Arithmetic.AbelianHeights.RelativeForm
