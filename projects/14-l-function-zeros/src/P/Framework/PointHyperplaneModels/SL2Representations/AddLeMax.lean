module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open Matrix
section
variable {A : Type} [CommRing A]
def specialLinearGroup_3 (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def specialLinearGroup (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def specialLinearGroup_2 (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem mulEqOne_86 (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem gEqK {g k : SpecialLinearGroup (Fin 2) A} (h00Impl : g 0 0 = k 0 0)
    (h01Impl : g 0 1 = k 0 1) (h10Impl : g 1 0 = k 1 0) (h11Impl : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem mulEqAdd_44 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem oneIdentity_125 (α : A) : specialLinearGroup_3 α 0 0 = 1 := rfl
@[simp] private theorem valueEqZero_459 (α : A) : specialLinearGroup_3 α 0 1 = 0 := rfl
@[simp] private theorem specialLinearGroupEq_2 (α : A) : specialLinearGroup_3 α 1 0 = α := rfl
@[simp] private theorem oneIdentity_139 (α : A) : specialLinearGroup_3 α 1 1 = 1 := rfl
@[simp] private theorem oneIdentity_191 (β : A) : specialLinearGroup β 0 0 = 1 := rfl
@[simp] private theorem specialLinearGroupEq_3 (β : A) : specialLinearGroup β 0 1 = β := rfl
@[simp] private theorem valueEqZero_512 (β : A) : specialLinearGroup β 1 0 = 0 := rfl
@[simp] private theorem oneIdentity_137 (β : A) : specialLinearGroup β 1 1 = 1 := rfl
@[simp] private theorem specialLinearGroupEq (t : Aˣ) : specialLinearGroup_2 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem valueEqZero_729 (t : Aˣ) : specialLinearGroup_2 t 0 1 = 0 := rfl
@[simp] private theorem valueEqZero_488 (t : Aˣ) : specialLinearGroup_2 t 1 0 = 0 := rfl
@[simp] private theorem tIdentity_16 (t : Aˣ) : specialLinearGroup_2 t 1 1 = t := rfl
private theorem gEqMul_3 (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = specialLinearGroup ((g 0 0 - 1) * c') * specialLinearGroup_3 (g 1 0) * specialLinearGroup ((g 1 1 - 1) * c') := by
  have hd := mulEqOne_86 g
  apply gEqK <;> simp [mulEqAdd_44]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem subgroupClosure [IsLocalRing A] :
    Subgroup.closure (Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup) = ⊤ := by
  set S := Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup
  have hL (a : A) : specialLinearGroup_3 a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : specialLinearGroup b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [gEqMul_3 k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = specialLinearGroup_3 (-1) * (specialLinearGroup_3 1 * g) by apply gEqK <;> simp [mulEqAdd_44]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [mulEqAdd_44, specialLinearGroupEq_2, oneIdentity_139, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← mulEqOne_86 g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem gEqMul (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = specialLinearGroup_2 t * specialLinearGroup β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using mulEqOne_86 g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, gEqK ?_ ?_ ?_ ?_⟩ <;>
    simp [mulEqAdd_44, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def addLeMax_2 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem fieldSimpInProof_2 {t : F} (ht : t ≠ 0) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 0 0 = 0 ∧ addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 0 1 = -t⁻¹ ∧
      addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 1 0 = t ∧ addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 1 1 = 0 := by
  simp [addLeMax_2, mulEqAdd_44, ht]
theorem mulEqTor (t : Fˣ) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t * (addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1)⁻¹ = specialLinearGroup_2 t := by
  obtain ⟨a0, a1, a2, a3⟩ := fieldSimpInProof_2 t.ne_zero
  obtain ⟨b0Impl, b1Impl, b2Impl, b3Impl⟩ := fieldSimpInProof_2 (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply gEqK <;> simp [mulEqAdd_44, *]
private theorem fieldSimpOneNeZero (a : F) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 * specialLinearGroup (-a) = specialLinearGroup_3 a * addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 := by
  obtain ⟨b0Impl, b1Impl, b2Impl, b3Impl⟩ := fieldSimpInProof_2 (F := F) one_ne_zero
  apply gEqK <;> simp [mulEqAdd_44, *]

end

private structure SpecialLinearGroupData {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  addEqMul_3 : ∀ a b, u (a + b) = u a * u b
  hAddEqMul_2 : ∀ a b, v (a + b) = v a * v b
  hMulEqPow : ∀ t ≠ 0, ∀ a, addLeMax_2 u v t * u a = v (-a / t ^ 2) * addLeMax_2 u v t
  hMulEqPow_2 : ∀ t ≠ 0, ∀ b, addLeMax_2 u v t * v b = u (-(t ^ 2 * b)) * addLeMax_2 u v t
  hMulDistinct : ∀ s ≠ 0, ∀ t ≠ 0, addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹) =
    addLeMax_2 u v (s * t) * (addLeMax_2 u v 1)⁻¹
private def submoduleLeSum {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹
private def specialLinearGroup_5 {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then submoduleLeSum u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace SpecialLinearGroupData
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem valuationLeGam (R : SpecialLinearGroupData u v) : u 0 = 1 := by simpa using R.addEqMul_3 0 0
private theorem oneIdentity_158 (R : SpecialLinearGroupData u v) : v 0 = 1 := by simpa using R.hAddEqMul_2 0 0
private theorem eqInvIffMulEqOneNegAddCancelEq (R : SpecialLinearGroupData u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.addEqMul_3, neg_add_cancel, R.valuationLeGam])
private theorem eqInvIffMulEqOneNegAddCancelEq_2 (R : SpecialLinearGroupData u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.hAddEqMul_2, neg_add_cancel, R.oneIdentity_158])
private theorem invNegRootEq (R : SpecialLinearGroupData u v) (t : F) : addLeMax_2 u v (-t) = (addLeMax_2 u v t)⁻¹ := by
  simp only [addLeMax_2, inv_neg, neg_neg, R.eqInvIffMulEqOneNegAddCancelEq, R.eqInvIffMulEqOneNegAddCancelEq_2]
  group
private theorem mulIdentity_856 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    addLeMax_2 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.hMulEqPow t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, addLeMax_2]
  group
private theorem rangeIdentity_8 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * addLeMax_2 u v t * v t⁻¹ := by
  rw [R.mulIdentity_856 ht, R.eqInvIffMulEqOneNegAddCancelEq_2]
  group
private theorem mulIdentity_799 (R : SpecialLinearGroupData u v) (a : F) :
    addLeMax_2 u v 1 * u a = v (-a) * addLeMax_2 u v 1 := by
  simpa using R.hMulEqPow 1 one_ne_zero a
private theorem mulIdentity_526 (R : SpecialLinearGroupData u v) (b : F) :
    addLeMax_2 u v 1 * v b = u (-b) * addLeMax_2 u v 1 := by
  simpa using R.hMulEqPow_2 1 one_ne_zero b
private theorem mulEqPow_36 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * submoduleLeSum u v t = submoduleLeSum u v t * v (β * t ^ 2) := by
  have h1 := R.mulIdentity_799 (-(β * t ^ 2))
  have h2 := R.hMulEqPow t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [submoduleLeSum, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem mulIdentity_738 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    addLeMax_2 u v 1 * submoduleLeSum u v t = addLeMax_2 u v t⁻¹ := by
  have isUnitComap (a : F) : addLeMax_2 u v 1 * u a * (addLeMax_2 u v 1)⁻¹ = v (-a) := by
    rw [R.mulIdentity_799, mul_inv_cancel_right]
  have comapIffValuation (b : F) : addLeMax_2 u v 1 * v (-b) * (addLeMax_2 u v 1)⁻¹ = u b := by
    rw [R.mulIdentity_526, neg_neg, mul_inv_cancel_right]
  have hn : addLeMax_2 u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.mulIdentity_856 (inv_ne_zero ht), inv_inv, ← comapIffValuation t⁻¹, ← isUnitComap t, submoduleLeSum, hn]
  group
private theorem mulIdentity_575 (R : SpecialLinearGroupData u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    addLeMax_2 u v s * submoduleLeSum u v t = addLeMax_2 u v (s * t⁻¹) := by
  have e := R.hMulDistinct s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc addLeMax_2 u v s * submoduleLeSum u v t
      = addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v 1 * submoduleLeSum u v t) := by group
    _ = _ := by rw [R.mulIdentity_738 ht]; exact mul_right_cancel e
private theorem mulIdentity_672 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    addLeMax_2 u v 1 * addLeMax_2 u v t = submoduleLeSum u v (-t⁻¹) := by
  have h4 := R.hMulDistinct (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.invNegRootEq, mul_inv_cancel] at h4
  have e := R.mulIdentity_575 (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [submoduleLeSum, R.invNegRootEq, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.mulIdentity_738 ht
  simp only [submoduleLeSum] at o
  rw [submoduleLeSum, R.invNegRootEq, ← e, ← o, ← mul_one (addLeMax_2 u v 1 * addLeMax_2 u v t), ← h4]
  group

private theorem mulIdentity_527 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    specialLinearGroup_5 u v g = submoduleLeSum u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [specialLinearGroup_5, h]
private theorem mulIdentity_774 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    specialLinearGroup_5 u v g = v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [specialLinearGroup_5, h]
private theorem mulIdentityEq_3 (b : F) : specialLinearGroup_5 u v (specialLinearGroup b) = v b := by
  rw [mulIdentity_527 rfl]; simp [submoduleLeSum]
private theorem oneIdentity_155 (R : SpecialLinearGroupData u v) : specialLinearGroup_5 u v 1 = 1 := by
  rw [mulIdentity_527 (by simp)]; simp [submoduleLeSum, R.oneIdentity_158]
private theorem fieldSimpOneNeZeroEq (R : SpecialLinearGroupData u v) :
    specialLinearGroup_5 u v (addLeMax_2 specialLinearGroup_3 specialLinearGroup 1) = addLeMax_2 u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := fieldSimpInProof_2 (F := F) one_ne_zero
  rw [mulIdentity_774 (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.oneIdentity_158]
private theorem mulIdentity_577 (R : SpecialLinearGroupData u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (specialLinearGroup β * g) = v β * specialLinearGroup_5 u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := mulEqOne_86 g
    rw [h, mul_zero, sub_zero] at hd
    rw [mulIdentity_527 (by simp [mulEqAdd_44, h]), mulIdentity_527 h, ← mul_assoc,
      R.mulEqPow_36 (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.hAddEqMul_2]
    congr 2 <;> simp [mulEqAdd_44]; ring
  · rw [mulIdentity_774 (by simpa [mulEqAdd_44] using h), mulIdentity_774 h, ← mul_assoc, ← mul_assoc,
      ← R.hAddEqMul_2]
    congr 3
    all_goals simp [mulEqAdd_44]
    field_simp
    ring
private theorem mulIdentity_645 (R : SpecialLinearGroupData u v) (g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (addLeMax_2 specialLinearGroup_3 specialLinearGroup 1 * g) = addLeMax_2 u v 1 * specialLinearGroup_5 u v g := by
  obtain ⟨finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym⟩ := fieldSimpInProof_2 (F := F) one_ne_zero
  have e0 (j) : (addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 * g) 0 j = -g 1 j := by simp [mulEqAdd_44, finsuppStrictBound, w1Impl]
  have e1 (j) : (addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 * g) 1 j = g 0 j := by simp [mulEqAdd_44, w2Impl, submoduleExpSym]
  have hdetImpl := mulEqOne_86 g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at hdetImpl
    have hd := right_ne_zero_of_mul_eq_one hdetImpl
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hdetImpl
    rw [mulIdentity_774 (by rw [e1, ha]; exact inv_ne_zero hd), mulIdentity_527 hc, ← mul_assoc,
      R.mulIdentity_738 hd, e0, e1, e1, ha, hc]
    simp [R.oneIdentity_158]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at hdetImpl
      field_simp
      linear_combination -hdetImpl
    rw [mulIdentity_527 (by rw [e1, ha]), mulIdentity_774 hc, ha, zero_div, R.oneIdentity_158, one_mul,
      ← mul_assoc, R.mulIdentity_672 hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [mulIdentity_774 (by rwa [e1]), mulIdentity_774 hc, ← mul_assoc, ← mul_assoc, R.mulIdentity_526,
    R.rangeIdentity_8 hx, mul_assoc _ (addLeMax_2 u v 1), R.mulIdentity_672 hc, mul_assoc (_ * _) (v _),
    R.mulEqPow_36 hc', ← mul_assoc, mul_assoc (v _) (addLeMax_2 u v (-(g 0 0 / g 1 0))),
    R.mulIdentity_575 hx hc', mul_assoc _ (v _), ← R.hAddEqMul_2, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -hdetImpl
private def multipliersInProof (R : SpecialLinearGroupData u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, specialLinearGroup_5 u v (x * g) = specialLinearGroup_5 u v x * specialLinearGroup_5 u v g}
  one_mem' g := by rw [one_mul, R.oneIdentity_155, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.oneIdentity_155] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem mulIdentity_745 (R : SpecialLinearGroupData u v) (x g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (x * g) = specialLinearGroup_5 u v x * specialLinearGroup_5 u v g := by
  have hU (b : F) : specialLinearGroup b ∈ R.multipliersInProof := fun g => by
    rw [R.mulIdentity_577, mulIdentityEq_3]
  have hW : addLeMax_2 specialLinearGroup_3 specialLinearGroup 1 ∈ R.multipliersInProof := fun g => by
    rw [R.mulIdentity_645, R.fieldSimpOneNeZeroEq]
  have : ⊤ ≤ R.multipliersInProof := by
    rw [← subgroupClosure (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (fieldSimpOneNeZero a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem mulIdentityNegNegEq (R : SpecialLinearGroupData u v) (a : F) : specialLinearGroup_5 u v (specialLinearGroup_3 a) = u a := by
  have h := R.mulIdentity_745 (specialLinearGroup_3 a) (addLeMax_2 specialLinearGroup_3 specialLinearGroup 1)
  rw [← fieldSimpOneNeZero, R.mulIdentity_745, R.fieldSimpOneNeZeroEq, mulIdentityEq_3, R.mulIdentity_526,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end SpecialLinearGroupData
theorem existsSpecialLinearGroup {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hvImpl : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, addLeMax_2 u v t * u a = v (-a / t ^ 2) * addLeMax_2 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, addLeMax_2 u v t * v b = u (-(t ^ 2 * b)) * addLeMax_2 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹) =
      addLeMax_2 u v (s * t) * (addLeMax_2 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (specialLinearGroup_3 a) = u a) ∧ ∀ b, ρ (specialLinearGroup b) = v b := by
  have R : SpecialLinearGroupData u v := ⟨hu, hvImpl, h₁, h₂, h₃⟩
  exact ⟨⟨⟨specialLinearGroup_5 u v, R.oneIdentity_155⟩, R.mulIdentity_745⟩, R.mulIdentityNegNegEq,
    fun b => SpecialLinearGroupData.mulIdentityEq_3 b⟩

end ArithmeticProofFramework.ResidueGeometry
