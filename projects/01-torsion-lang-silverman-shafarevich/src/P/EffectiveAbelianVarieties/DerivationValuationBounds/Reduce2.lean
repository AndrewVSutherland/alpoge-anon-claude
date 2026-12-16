module

public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Trace
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev DepSubalgebraEndDegreeDepData := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : DepSubalgebraEndDegreeDepData w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem reduceIdentity_4 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem reduceIdentity {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem reduceEqOne : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem reduceIdentity_7 {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s hasImpl ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hasImpl, Finset.sum_insert hasImpl,
      reduceIdentity_4 (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem reduceIffValuation_2 {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem reduceIdentity_6 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← reduceIdentity_4 (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem reduceIffValuation {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← reduceIdentity_6 hx hy, reduceIffValuation_2 (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def submonoidInProof_36 : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ valuationLtOne_11 E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def submonoidInProof_30 (q : subgroupOfInProof E w) : submonoidInProof_36 (E := E) (w := w) →* DepSubalgebraEndDegreeDepData w where
  toFun x := reduce w (quotientOutInProof_2 E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduceEqOne
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [reduceIdentity] <;> rw [quotientOutMembership q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem injectiveSubmonoid :
    Function.Injective (submonoidInProof_30 (E := E) (w := w)) := by
  intro q q' hqqImpl
  set σ := quotientOutInProof_2 E w q
  set σ' := quotientOutInProof_2 E w q'
  have hσ : σ ∈ mvPowerSeriesIdentity E w := quotientOutMembership q
  have hσ' : σ' ∈ mvPowerSeriesIdentity E w := quotientOutMembership q'
  have hτ : σ⁻¹ * σ' ∈ valuationLtOne_11 E w := by
    refine rootValuationSubringMem (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have hred : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun hqqImpl ⟨x, hx, hxI⟩
    rw [reduceIffValuation (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at hred
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := hred
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem reduceNeZero (t : subgroupOfInProof E w → DepSubalgebraEndDegreeDepData w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ valuationLtOne_11 E w, ι x = x) ∧
      ∑ q, t q * reduce w (quotientOutInProof_2 E w q x) ≠ 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hind := (linearIndependent_monoidHom (submonoidInProof_36 (E := E) (w := w)) (DepSubalgebraEndDegreeDepData w)).comp _
    injectiveSubmonoid
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact hNeInProof x.1 x.2.1 x.2.2

theorem existsEqOrNeMapZero {y : N} (hy : ∀ ι ∈ valuationLtOne_11 E w, ι y = y) :
    ∃ z, (∀ ρ ∈ mvPowerSeriesIdentity E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have hvalImpl : ∀ q, w (quotientOutInProof_2 E w q y / y) = 1 := fun q => by
    rw [map_div₀, quotientOutMembership q, div_self hwy]
  set t : subgroupOfInProof E w → DepSubalgebraEndDegreeDepData w := fun q => reduce w (quotientOutInProof_2 E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [reduceIffValuation_2 (hvalImpl _).le, hvalImpl _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := reduceNeZero t ht
  have hyx : ∀ ι ∈ valuationLtOne_11 E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => traceIdentity_46 hyx hρ, ?_⟩
  have htermImpl : ∀ q ∈ (Finset.univ : Finset (subgroupOfInProof E w)),
      w (quotientOutInProof_2 E w q y / y * quotientOutInProof_2 E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, hvalImpl q, one_mul, quotientOutMembership q]; exact hx
  have hdivImpl : trace E w (y * x) / y = ∑ q, quotientOutInProof_2 E w q y / y * quotientOutInProof_2 E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [hdivImpl]; exact w.map_sum_le htermImpl
  have hred : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [hdivImpl, reduceIdentity_7 _ _ htermImpl]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [reduceIdentity (hvalImpl q).le (by rw [quotientOutMembership q]; exact hx)]
  have honeImpl : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => hred ((reduceIffValuation_2 hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at honeImpl

theorem distBound_87 {c : N} (hCIdentity_3 : ∀ ι ∈ valuationLtOne_11 E w, ι c = c)
    (hComputableGt : ∀ ρ ∈ mvPowerSeriesIdentity E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ mvPowerSeriesIdentity E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : subgroupOfInProof E w → DepSubalgebraEndDegreeDepData w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, hIntegerIdentity_2, hsum⟩ := reduceNeZero _ ht
  have htermImpl : ∀ q ∈ (Finset.univ : Finset (subgroupOfInProof E w)), w (quotientOutInProof_2 E w q u) ≤ 1 :=
    fun q _ => by rw [quotientOutMembership q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le htermImpl
  have hred : reduce w (trace E w u) ≠ 0 := by
    rw [trace, reduceIdentity_7 _ _ htermImpl]
    simpa only [one_mul] using hsum
  have honeImpl : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => hred ((reduceIffValuation_2 hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [honeImpl]; exact one_ne_zero)
  have hcu : ∀ ι ∈ valuationLtOne_11 E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, hCIdentity_3 ι hι, hIntegerIdentity_2 ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, traceIdentity_46 hcu hρ, traceIdentity_46 hIntegerIdentity_2 hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (quotientOutInProof_2 E w q c - c) * quotientOutInProof_2 E w q u) / trace E w u := by
    have hsum' : ∑ q, (quotientOutInProof_2 E w q c - c) * quotientOutInProof_2 E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, honeImpl, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [quotientOutMembership q]; exact hu)).trans_lt
    (hComputableGt _ (quotientOutMembership q))

end Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
