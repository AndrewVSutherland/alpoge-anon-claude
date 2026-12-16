import P.BombieriLangHeights.ExplicitTowerBounds.Depth

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace CharZeroGenCondition

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem mvPolynomialNeZero {x : ι → K} {y : ι → F} (hxy : Specialises x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def subringInProof_234 (hxy : Specialises x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (mvPolynomialNeZero hxy hq) (mvPolynomialNeZero hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def valueImpl (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem valueEqAeval_3 {x : ι → K} {y : ι → F} (hxy : Specialises x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : valueImpl x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold valueImpl
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (mvPolynomialNeZero hxy hq) (mvPolynomialNeZero hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def mvPolynomialInProof_614 (hxy : Specialises x y) : subringInProof_234 x y hxy →+* F where
  toFun f := valueImpl x y f
  map_one' := by
    have h := valueEqAeval_3 (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := valueEqAeval_3 (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hqqImpl : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change valueImpl x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      valueImpl x y (aeval x p / aeval x q) * valueImpl x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, valueEqAeval_3 hxy hqqImpl, valueEqAeval_3 hxy hq, valueEqAeval_3 hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hqqImpl : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change valueImpl x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      valueImpl x y (aeval x p / aeval x q) + valueImpl x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (mvPolynomialNeZero hxy hq) (mvPolynomialNeZero hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, valueEqAeval_3 hxy hqqImpl, valueEqAeval_3 hxy hq, valueEqAeval_3 hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def valuationIdentity_4 (hxy : Specialises x y) : PointImpl K F := ⟨subringInProof_234 x y hxy, mvPolynomialInProof_614 x y hxy⟩

theorem valuationIdentityEqAeval_6 {x : ι → K} {y : ι → F} (hxy : Specialises x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (valuationIdentity_4 x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (valuationIdentity_4 x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [PointImpl.val, dif_pos hmem]
  exact valueEqAeval_3 hxy hq

theorem closureEqTop {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : Specialises x y) :
    Subfield.closure ((valuationIdentity_4 x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((valuationIdentity_4 x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end CharZeroGenCondition

open CharZeroGenCondition in
theorem valuationIdentityAeval_2 : CharZeroGenCondition := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨valuationIdentity_4 x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, closureEqTop hx hxy⟩
  · funext b
    have h := valuationIdentityEqAeval_6 (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ hvImpl
    rw [valuationIdentityEqAeval_6 hxy hq] at hvImpl
    have hp : aeval y p ≠ 0 := fun h => hvImpl (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end Arithmetic.TowerFactorials
