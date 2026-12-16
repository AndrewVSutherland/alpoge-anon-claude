import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace FinsuppMembershipOrderCondition

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma orderIdentity (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [orderIdentity j hz]; omega

lemma isIntegralIff_3 {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma algebraMapEqHahnSeries_4 (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma algebraMapMembership_32 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [isIntegralIff_3, AlgHom.commutes, algebraMapEqHahnSeries_4]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma valuationIff_103 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma valuationIffOrder {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [valuationIff_103 _ hz, isIntegralIff_3, orderIdentity j hz]; omega

lemma orderEqZero {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [isIntegralIff_3] at h1 h2; rw [orderIdentity j hz] at h2; omega

lemma coeffEqZero_67 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((valuationIffOrder hz).mp h)

lemma valuationLtOne_152 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : AlgebraMapHahnSeriesCondition j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [valuationIffOrder hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma valuationLtOne_131 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : AlgebraMapHahnSeriesCondition j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [valuationIffOrder hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (isIntegralIff_3.mpr hj.2.1.ge) (algebraMapMembership_32 j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraMapEqHahnSeries_4, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have hNeInProof : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply hNeInProof; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma valuationLeMax_2 {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma algebraMapBound (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (valuationLeMax_2 (hκ c))
  have h := valuationLeMax_2 (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have hNeInProof : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr hNeInProof)).mp h

lemma valuationEqOne_27 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (algebraMapBound hκ hc).symm), algebraMapBound hκ hc]

lemma valuationLtOne_65 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuationLeMax_2 hA)) ha

lemma sMemP {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma valuationStrictBound_22 {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (valuationLeMax_2 (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (valuationLeMax_2 (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma aevalMemAdjoin (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma valuationLtOne_138 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (hzPImpl : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact valuationLtOne_65 hz (aevalMemAdjoin hκ hzPImpl r)

lemma sMemValuation (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (hzPImpl : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := sMemP (hs ▸ aevalMemAdjoin hκ hzPImpl p)
  refine ⟨hsP, valuationStrictBound_22 ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact valuationLtOne_138 hκ hzPImpl hz p

lemma valuationLtOne_29 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (hzPImpl : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (valuationLtOne_138 hκ hzPImpl hz p)
    (Valuation.map_add_lt _ (valuationLtOne_65 (valuationLtOne_138 hκ hzPImpl hz q) hsP) (valuationLtOne_65 hs (hκ _)))

end


def instProperSpaceMatrix (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def memOfValuationLeOne (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def memOfValuationLeOne_2 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def memOfValuationLeOne_3 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev ackBound (t : κ) (x y : K) : K := aeval x (instProperSpaceMatrix t) + aeval x (-memOfValuationLeOne t) * y

abbrev isIntegralToSubring (t : κ) (x y : K) : K := aeval x (instProperSpaceMatrix t) + aeval x (memOfValuationLeOne t) * y

lemma aevalEqAlgebraMap_51 (t : κ) (x : K) : aeval x (finsuppMembership t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [finsuppMembership, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma finsuppMembershipEqPow_4 (t : κ) : finsuppMembership t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [finsuppMembership, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma finsuppMembershipEqPow_3 (t : κ) : (finsuppMembership t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [finsuppMembershipEqPow_4]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma baseIdentity (t : κ) (x y : K) :
    valuationIdentity_6 (algebraMap κ K t) x y = ackBound t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [valuationIdentity_6, ackBound, instProperSpaceMatrix, memOfValuationLeOne, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma lamIdentity_9 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (finsuppMembership t)) :
    ackBound t x y * isIntegralToSubring t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [aevalEqAlgebraMap_51] at hy
  simp only [ackBound, isIntegralToSubring, instProperSpaceMatrix, memOfValuationLeOne, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma valuationIdentityEqAeval (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    valuationIdentity_6 (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (memOfValuationLeOne_2 t) + aeval x⁻¹ (-memOfValuationLeOne_3 t) * (y / x ^ 3) := by
  rw [baseIdentity]
  simp only [ackBound, instProperSpaceMatrix, memOfValuationLeOne, memOfValuationLeOne_2, memOfValuationLeOne_3, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma valueNeZero_509 (h6Impl : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 h6Impl

lemma expIdentity_5 (t : κ) : (instProperSpaceMatrix t).eval 0 + (-memOfValuationLeOne t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [instProperSpaceMatrix, memOfValuationLeOne]; ring
lemma e2 (t : κ) : (instProperSpaceMatrix t).eval 0 + (memOfValuationLeOne t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [instProperSpaceMatrix, memOfValuationLeOne]; ring
lemma e3Impl (t : κ) : (instProperSpaceMatrix t).eval 1 + (-memOfValuationLeOne t).eval 1 * 3 = 12 := by
  simp [instProperSpaceMatrix, memOfValuationLeOne]; ring
lemma e4 (t : κ) : (instProperSpaceMatrix t).eval 1 + (memOfValuationLeOne t).eval 1 * -3 = 12 := by
  simp [instProperSpaceMatrix, memOfValuationLeOne]; ring
lemma e5 (t : κ) : (memOfValuationLeOne_2 t).eval 0 + (-memOfValuationLeOne_3 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [memOfValuationLeOne_2, memOfValuationLeOne_3]; ring
lemma e6 (t : κ) : (memOfValuationLeOne_2 t).eval 0 + (-memOfValuationLeOne_3 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [memOfValuationLeOne_2, memOfValuationLeOne_3]; ring


lemma orderIdentity_2 (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma orderIdentity_3 (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma algebraMapEqZero (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, algebraMapEqHahnSeries_4, HahnSeries.order_C]

lemma algebraMapEqOne_16 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : AlgebraMapHahnSeriesCondition j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma valuationLtOne_117 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [valuationIffOrder hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma zMemV (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have hz0Impl : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [valuationIff_103 V (inv_ne_zero hz0Impl), inv_inv]; exact hzV
  have hordImpl : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [orderIdentity j hz0Impl] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← hordImpl]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero hz0Impl)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    valuationEqOne_27 hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [orderIdentity j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from hordImpl.ge) (algebraMapMembership_32 j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraMapEqHahnSeries_4, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (valuationIffOrder he0).mp (valuationLtOne_117 hm hcc)
  omega


lemma valuationIdentityEqAlgebraMap_5 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (finsuppMembership t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : isIntegralToSubring t x y ≠ 0) :
    valuationIdentity_6 (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / isIntegralToSubring t x y := by
  rw [baseIdentity, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination lamIdentity_9 t x y hy

lemma existsMvPolynomialAeval (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (h6Impl : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (ht0Impl : t ≠ 0) (ht2Impl : 3 * t - 1 ≠ 0)
    (addBound_7 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (finsuppMembership t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (finsuppMembership t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    valuationIdentity_6 (algebraMap κ K t) x y ∈ P ∧ (valuationIdentity_6 (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have hAlgebraMapIdentity_101 : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr addBound_7
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [hAlgebraMapIdentity_101]; exact (_root_.map_ne_zero _).mpr ht2Impl
  have hValuationIdentity_15 : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact algebraMapBound hκ addBound_7
  have hValuationIdentity_96 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [hAlgebraMapIdentity_101]; exact algebraMapBound hκ ht2Impl
  have hN := lamIdentity_9 t x y hy
  have hprodImpl : ackBound t x y * isIntegralToSubring t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : isIntegralToSubring t x y ≠ 0 := right_ne_zero_of_mul hprodImpl
  have hc1 := valuationIdentityEqAlgebraMap_5 t x y hy hT hx0 hcon
  have hc2Impl : (valuationIdentity_6 (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / ackBound t x y := by rw [baseIdentity, inv_div]
  have hc3 : (valuationIdentity_6 (algebraMap κ K t) x y)⁻¹ =
      isIntegralToSubring t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have hEqInProof_38 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have hyP : y ∈ P := sMemP (hy ▸ aevalMemAdjoin hκ hxP _)
    have mvPolynomialInProof_561 : ackBound t x y ∈ P := add_mem (aevalMemAdjoin hκ hxP _) (mul_mem (aevalMemAdjoin hκ hxP _) hyP)
    have hAddMemIdentity_5 : isIntegralToSubring t x y ∈ P := add_mem (aevalMemAdjoin hκ hxP _) (mul_mem (aevalMemAdjoin hκ hxP _) hyP)
    have hSubEqSubMem : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (valuationLeMax_2 hxP).lt_or_eq with hlt | heq
      · have hValueNonneg_37 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sMemValuation hκ hxP hValueNonneg_37 hy (b := 3 * t) (by simp [finsuppMembership]; ring)
        rcases hb with hb | hb
        · exact (hj hValueNonneg_37 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := valuationLtOne_29 hκ hxP hyP hValueNonneg_37 hb' (instProperSpaceMatrix t) (memOfValuationLeOne t)
          rw [e2] at this
          have hvImpl := valuationEqOne_27 hκ (mul_ne_zero (valueNeZero_509 h6Impl h2) (pow_ne_zero 2 ht0Impl)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   hvImpl, div_one]
          exact valuationLeMax_2 (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) hEqInProof_38) P.one_mem) 2)
            (pow_mem hSubEqSubMem 4))
      · rw [baseIdentity]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, hValuationIdentity_15, heq]; simpa using valuationLeMax_2 mvPolynomialInProof_561
    · rcases (valuationLeMax_2 hSubEqSubMem).lt_or_eq with hlt | heq
      · have hx1Impl : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sMemValuation hκ hxP hx1Impl hy (b := 3) (by simp [finsuppMembership]; norm_num)
        rcases hb with hb | hb
        · have := valuationLtOne_29 hκ hxP hyP hx1Impl hb (instProperSpaceMatrix t) (-memOfValuationLeOne t)
          rw [e3Impl] at this
          have hvImpl := valuationEqOne_27 hκ (valueNeZero_509 h6Impl h2) this
          rw [hc2Impl]; apply P.mem_of_valuation_le_one; rw [map_div₀, hvImpl, div_one]
          exact valuationLeMax_2 (mul_mem (pow_mem (sub_mem hEqInProof_38 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi hx1Impl (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, hValuationIdentity_96, heq]; simpa using valuationLeMax_2 hAddMemIdentity_5
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, valuationIff_103 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have hb0Impl : (2 * (t + 1)) ^ 2 = (reflect 6 (finsuppMembership t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), finsuppMembershipEqPow_3]; ring
    obtain ⟨hwP, hb⟩ := sMemValuation hκ hu hu1 hw hb0Impl
    have hinf := valuationIdentityEqAeval t x y hx0 hT
    have key : P.valuation (valuationIdentity_6 (algebraMap κ K t) x y) = 1 := by
      have hv2Impl : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, hValuationIdentity_15, one_pow]
      rcases hb with hb | hb
      · have := valuationLtOne_29 hκ hu hwP hu1 hb (memOfValuationLeOne_2 t) (-memOfValuationLeOne_3 t)
        rw [e5, ← hinf] at this
        have h := valuationEqOne_27 hκ (pow_ne_zero 2 addBound_7) this
        rwa [map_mul, hv2Impl, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := valuationLtOne_29 hκ hu hwP hu1 hb' (memOfValuationLeOne_2 t) (-memOfValuationLeOne_3 t)
        rw [e6, ← hinf] at this
        have h := valuationEqOne_27 hκ (pow_ne_zero 2 ht2Impl) this
        rwa [map_mul, hv2Impl, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma singleMemAntidiagonalTupleMem {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : AlgebraMapHahnSeriesCondition j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuationLtOne_152 hj).le) (algebraMapMembership_32 j a)

lemma yMembership_6 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : AlgebraMapHahnSeriesCondition j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuationLtOne_131 hj).le) (algebraMapMembership_32 j b)

lemma termNotGt (t : κ) (x y : K) (hy : y ^ 2 = aeval x (finsuppMembership t)) (ht2Impl : 3 * t - 1 ≠ 0)
    (addBound_7 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : ackBound t x y ≠ 0 ∧ isIntegralToSubring t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr addBound_7
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr ht2Impl
  have hprodImpl : ackBound t x y * isIntegralToSubring t x y ≠ 0 := by
    rw [lamIdentity_9 t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul hprodImpl, right_ne_zero_of_mul hprodImpl⟩

lemma valuationIdentityIdentity_83 (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : AlgebraMapHahnSeriesCondition i x y 1 (-3)) (h6Impl : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (ht2Impl : 3 * t - 1 ≠ 0) (addBound_7 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (finsuppMembership t)) : (i (valuationIdentity_6 (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (termNotGt t x y hy ht2Impl addBound_7 hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr addBound_7
  have := valuationLtOne_29 (algebraMapMembership_32 i) (singleMemAntidiagonalTupleMem hi) (yMembership_6 hi) (valuationLtOne_152 hi) (valuationLtOne_131 hi) (instProperSpaceMatrix t) (memOfValuationLeOne t)
  rw [e4] at this
  have hvImpl := orderEqZero (valuationEqOne_27 (algebraMapMembership_32 i) (valueNeZero_509 h6Impl h2) this)
  have hc : valuationIdentity_6 (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (isIntegralToSubring t x y)⁻¹ := by
    rw [valuationIdentityEqAlgebraMap_5 t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have hx1Impl : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, orderIdentity_2 i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 ht2Impl))
    (pow_ne_zero 4 hx1Impl)) (inv_ne_zero hcon), orderIdentity_2 i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 ht2Impl)) (pow_ne_zero 4 hx1Impl), orderIdentity i hcon, orderIdentity_3, algebraMapEqZero, algebraMapEqOne_16 hi, hvImpl]
  norm_num

lemma valuationIdentityIdentity_79 (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : AlgebraMapHahnSeriesCondition j x y 0 (3 * t)) (h6Impl : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (ht0Impl : t ≠ 0) (addBound_7 : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (valuationIdentity_6 (algebraMap κ K t) x y)).order = -4 := by
  have := valuationLtOne_29 (algebraMapMembership_32 j) (singleMemAntidiagonalTupleMem hj) (yMembership_6 hj) (valuationLtOne_152 hj) (valuationLtOne_131 hj) (instProperSpaceMatrix t) (-memOfValuationLeOne t)
  rw [expIdentity_5] at this
  have hvv : (ring j).valuation (ackBound t x y) = 1 :=
    valuationEqOne_27 (algebraMapMembership_32 j) (mul_ne_zero (valueNeZero_509 h6Impl h2) (pow_ne_zero 2 ht0Impl)) this
  have hnum : ackBound t x y ≠ 0 := fun h => by rw [h, map_zero] at hvv; exact zero_ne_one hvv
  have hvImpl := orderEqZero hvv
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 addBound_7)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : valuationIdentity_6 (algebraMap κ K t) x y =
      ackBound t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [baseIdentity, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, orderIdentity_2 j hnum (inv_ne_zero hD), orderIdentity j hD, orderIdentity_2 j hc0 (pow_ne_zero 4 hx'),
    algebraMapEqZero, orderIdentity_3, algebraMapEqOne_16 hj, hvImpl]
  norm_num


lemma valuationIdentityIdentity_109 (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : AlgebraMapHahnSeriesCondition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (addBound_7 : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (valuationIdentity_6 (algebraMap κ K t) x y)).order = 0 ∧
      (q (valuationIdentity_6 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr addBound_7
  have hinf := valuationIdentityEqAeval t x y hx0 hT
  have := valuationLtOne_29 (algebraMapMembership_32 q) (singleMemAntidiagonalTupleMem hq) (yMembership_6 hq) (valuationLtOne_152 hq) (valuationLtOne_131 hq) (memOfValuationLeOne_2 t) (-memOfValuationLeOne_3 t)
  rw [e5, ← hinf] at this
  have h1 : (ring q).valuation (valuationIdentity_6 (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : valuationIdentity_6 (algebraMap κ K t) x y - algebraMap κ K 1 = (valuationIdentity_6 (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact valuationLtOne_65 this (algebraMapMembership_32 q _)
  have hvImpl := valuationEqOne_27 (algebraMapMembership_32 q) one_ne_zero h1
  refine ⟨orderEqZero hvImpl, ?_⟩
  have := coeffEqZero_67 h1
  rw [map_sub, AlgHom.commutes, algebraMapEqHahnSeries_4, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma isIntegralAdjoin_8 (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma aevalIdentity_668 {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma subsingletonElimGt (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [algebraMapBound hκ hc] at h; exact lt_irrefl _ h

lemma coeffEqZero_112 (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : AlgebraMapHahnSeriesCondition Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (listHeightLog_2 : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := algebraMapMembership_32 Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [aevalIdentity_668 hx0 p hp, aevalIdentity_668 hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have tendstoAtTop_26 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * tendstoAtTop_26
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact valuationLtOne_65 (valuationLtOne_152 hQ) (mul_mem (pow_mem (singleMemAntidiagonalTupleMem hQ) k) listHeightLog_2)
  have h2 := valuationLtOne_29 hκ (singleMemAntidiagonalTupleMem hQ) (yMembership_6 hQ) (valuationLtOne_152 hQ) (valuationLtOne_131 hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := subsingletonElimGt _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma completionIdentity (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : AlgebraMapHahnSeriesCondition j x y 0 (3 * t))
    (hj' : AlgebraMapHahnSeriesCondition j' x y 0 (-(3 * t))) (hq : AlgebraMapHahnSeriesCondition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : AlgebraMapHahnSeriesCondition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (h6Impl : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (ht0Impl : t ≠ 0) (ht1Impl : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : ValuationSubringAlgebraMapCondition j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have hAlgebraMapIdentity_12 : (j x).order = 1 := by simpa using algebraMapEqOne_16 hj
  have hOrderEqOrderIdentity : (j x⁻¹).order = -1 := by rw [orderIdentity j hx0, hAlgebraMapIdentity_12]
  have listHeightLog : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply isIntegralAdjoin_8
    intro V hHBSubmoduleIdentity hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V hHBSubmoduleIdentity hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply zMemV j V hHBSubmoduleIdentity hex
      rw [orderIdentity_2 j listHeightLog (pow_ne_zero 2 hx0), orderIdentity_3, hAlgebraMapIdentity_12]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have hMemOfValuationLeOne : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, AlgebraMapHahnSeriesCondition Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (algebraMapMembership_32 Q) ⟨x⁻¹, singleMemAntidiagonalTupleMem hQ, by rw [hOrderEqOrderIdentity]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have hq2Impl : qq.natDegree ≤ k := le_max_right _ _
  have c1 := coeffEqZero_112 x y h q _ hq hx0 (hMemOfValuationLeOne q _ hq) p qq hpq k hp hq2Impl
  have c2 := coeffEqZero_112 x y h q' _ hq' hx0 (hMemOfValuationLeOne q' _ hq') p qq hpq k hp hq2Impl
  have hEquivIdentity_2 : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 ht1Impl))
  have hpk : p.coeff (k + 3) = 0 := by rw [hEquivIdentity_2, zero_mul, add_zero] at c1; exact c1
  have hqqImpl : qq = 0 := by
    by_contra hq0Impl
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at hEquivIdentity_2; exact hq0Impl (leadingCoeff_eq_zero.mp hEquivIdentity_2)
    · have hk3 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [hk3] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have hk3 : k + 3 = p.natDegree := by rw [hqqImpl, natDegree_zero] at hk; omega
    rw [hk3] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [hqqImpl, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply valuationEqOne_27 (algebraMapMembership_32 j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero h6Impl ht0Impl))
    have := valuationLtOne_131 hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have hyneImpl : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (algebraMapMembership_32 j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [orderIdentity j hyneImpl]; have := (valuationIffOrder hyneImpl).mp (valuationLtOne_131 hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := valuationLtOne_152 hj'
  have hxP := singleMemAntidiagonalTupleMem hj'
  have hκ := algebraMapMembership_32 j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply subsingletonElimGt (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact valuationLtOne_65 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply subsingletonElimGt (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact valuationLtOne_65 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have hContDiffOnIdentity : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [hContDiffOnIdentity, algebraMapEqZero] at hhi; exact lt_irrefl _ hhi


theorem rangeEqIdeal (orderTopInProof : IndependentGeneratorDimensionData) (pop : PointAbsoluteValueCondition) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : TranscendentalAevalCondition_2 (finsuppMembership t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, OrderCondition_2 i j 4 (valuationIdentity_6 (algebraMap κ K t) x y) ∧
      ∀ h, ValuationSubringAlgebraMapCondition j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (valuationIdentity_6 (algebraMap κ K t) x y)).order = 0 ∧
        (q (valuationIdentity_6 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have h6Impl : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have addBound_7 : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have ht2Impl : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have hcImpl := left_ne_zero_of_mul hc'
  have ht1Impl : t + 1 ≠ 0 := right_ne_zero_of_mul hcImpl
  have ht0Impl : t ≠ 0 := left_ne_zero_of_mul hcImpl
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply h6Impl; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply h6Impl; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (orderTopInProof.orderInProof_2 κ t h6Impl).1 hc
  have hsep := good.2.1
  have hDegreeOfIdentity : 0 < (finsuppMembership t).natDegree := by rw [good.2.2.1]; norm_num
  have psImpl := orderTopInProof.evalCondition κ K (finsuppMembership t) x y h2 hsep hDegreeOfIdentity hH
  have rev := orderTopInProof.reverse κ K 2 (finsuppMembership t) good
  have hHImpl := rev.2.2 x y hH
  have hRevIdentity_2 := orderTopInProof.evalCondition κ K _ _ _ h2 rev.1 rev.2.1 hHImpl
  have inlEqMvPolynomial := orderTopInProof.normal κ K (finsuppMembership t) x y h2 hsep hDegreeOfIdentity hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (finsuppMembership t)) := hHImpl.2.1
  have hb0Impl : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (finsuppMembership t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (finsuppMembership t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), finsuppMembershipEqPow_3]; ring
  obtain ⟨i, hi⟩ := psImpl 1 (-3) (neg_ne_zero.mpr h3) (by simp [finsuppMembership]; norm_num)
  obtain ⟨j, hj⟩ := psImpl 0 (3 * t) (mul_ne_zero h3 ht0Impl) (by simp [finsuppMembership]; ring)
  obtain ⟨j', hj'⟩ :=
    psImpl 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 ht0Impl)) (by simp [finsuppMembership]; ring)
  obtain ⟨q, hq⟩ := hRevIdentity_2 0 (2 * (t + 1)) (mul_ne_zero h2 ht1Impl) (hb0Impl _ rfl)
  obtain ⟨q', hq'⟩ :=
    hRevIdentity_2 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 ht1Impl)) (hb0Impl _ (by ring))
  have hq3 : AlgebraMapHahnSeriesCondition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have hPowEqHq : AlgebraMapHahnSeriesCondition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have arithmeticActionDen := pop κ K (finsuppMembership t) x y h2 hsep hDegreeOfIdentity hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (hPj : ∃ z ∈ P, (j z).order < 0) =>
    existsMvPolynomialAeval t x y P hκ h6Impl h2 ht0Impl ht2Impl addBound_7 hx0 hx1 hy hw
      (fun h1 h1Impl => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (arithmeticActionDen i 1 (-3) hi P hκ h1 h1Impl z hz) (not_le.mpr hlt))
      (fun h1 h1Impl => by
        obtain ⟨z, hz, hlt⟩ := hPj
        exact absurd (arithmeticActionDen j 0 (3 * t) hj P hκ h1 h1Impl z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, algebraMapEqOne_16 hi⟩, ⟨_, algebraMapEqOne_16 hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi hPj => (hoff P hκ hPi hPj).1, fun P hκ hPi hPj => (hoff P hκ hPi hPj).2⟩,
    fun h hh => completionIdentity t x y j j' q q' hj hj' hq3 hPowEqHq h6Impl h2 ht0Impl ht1Impl hx0
      (fun f hf => (inlEqMvPolynomial.2.2 f).2.mp hf) h hh⟩, q, ⟨_, algebraMapEqOne_16 hq⟩,
    (valuationIdentityIdentity_109 t x y q hq3 addBound_7 hx0).1, (valuationIdentityIdentity_109 t x y q hq3 addBound_7 hx0).2⟩
  · rw [valuationIdentityIdentity_83 t x y i hi h6Impl h2 ht2Impl addBound_7 hx0 hx1 hy]; norm_num
  · rw [valuationIdentityIdentity_79 t x y j hj h6Impl h2 ht0Impl addBound_7 hx0]; norm_num

end FinsuppMembershipOrderCondition

theorem popInProof : GcdConditionCondition_6 := by
  intro orderTopInProof pop κ K _ _ _ t x y ht hH
  exact FinsuppMembershipOrderCondition.rangeEqIdeal orderTopInProof pop t x y ht hH

end Arithmetic.MilnorWood.SharpnessExamples
