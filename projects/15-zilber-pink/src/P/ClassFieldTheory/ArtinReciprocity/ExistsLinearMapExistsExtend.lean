import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

private def subgroupInProof_90 (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def aevalIdentity_3 (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def hvalImpl (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem cIdentity_60 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem mulEqSubringIdentity (a b : ZMod 2) : aevalIdentity_3 (a + b) = aevalIdentity_3 a * aevalIdentity_3 b := by
  rcases cIdentity_60 a with rfl | rfl <;> rcases cIdentity_60 b with rfl | rfl <;>
    simp [aevalIdentity_3]
  all_goals decide

private theorem aevalIdentityIdentity_123 (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    aevalIdentity_3 (∑ i ∈ s, t i) = ∏ i ∈ s, aevalIdentity_3 (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aevalIdentity_3]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mulEqSubringIdentity, ih]

private theorem addEqMul_67 (ι : Type*) (v w : ι → ZMod 2) :
    subgroupInProof_90 ι (v + w) = subgroupInProof_90 ι v * subgroupInProof_90 ι w := by
  funext i
  simp only [subgroupInProof_90, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem subgroupEqOne_2 (ι : Type*) : subgroupInProof_90 ι 0 = 1 := by
  funext i
  simp [subgroupInProof_90]

private theorem aevalIdentityEqZ_5 (z : ℂ) (hz : z = 1 ∨ z = -1) : aevalIdentity_3 (hvalImpl z) = z := by
  rcases hz with rfl | rfl
  · simp [aevalIdentity_3, hvalImpl]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [aevalIdentity_3, hvalImpl, this]

private theorem mulEqAdd_101 (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    hvalImpl (a * b) = hvalImpl a + hvalImpl b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hvalImpl, h1]
  all_goals decide

private theorem subtypeUnitsMulSelfEq (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | subgroupInProof_90 ι v ∈ S}
  add_mem' := by
    intro v w hvImpl hw
    simp only [Set.mem_ofPred_eq] at *
    rw [addEqMul_67]
    exact S.mul_mem hvImpl hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, subgroupEqOne_2]
    exact S.one_mem
  smul_mem' := by
    intro c v hvImpl
    rcases cIdentity_60 c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, subgroupEqOne_2]
      exact S.one_mem
    · simpa using hvImpl

private noncomputable def polynomialInProof_2 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  hvalImpl (f x : ℂ)

private theorem mulMemPolynomial (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    polynomialInProof_2 ι S f (x * y) = polynomialInProof_2 ι S f x + polynomialInProof_2 ι S f y := by
  simp only [polynomialInProof_2, map_mul, Units.val_mul]
  exact mulEqAdd_101 _ _ (subtypeUnitsMulSelfEq ι S f x) (subtypeUnitsMulSelfEq ι S f y)

private theorem polynomialEqZero_30 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    polynomialInProof_2 ι S f 1 = 0 := by
  simp [polynomialInProof_2, hvalImpl]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := polynomialInProof_2 ι S f ⟨subgroupInProof_90 ι w, w.2⟩
  map_add' v w := by
    have e : (⟨subgroupInProof_90 ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨subgroupInProof_90 ι v, v.2⟩ * ⟨subgroupInProof_90 ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, addEqMul_67, Subgroup.coe_mul])
    rw [e, mulMemPolynomial]
  map_smul' c w := by
    rcases cIdentity_60 c with rfl | rfl
    · have e : (⟨subgroupInProof_90 ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [subgroupEqOne_2])
      rw [e, polynomialEqZero_30, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem existsLinearMapExistsExtend {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with hvdef
  have hvImpl : subgroupInProof_90 ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [subgroupInProof_90, v, h]
    · simp [subgroupInProof_90, v, h]
  have hvSImpl : v ∈ W ι S := by
    show subgroupInProof_90 ι v ∈ S
    rw [hvImpl]
    exact x.2
  have hXEqDivMulCancel : (⟨subgroupInProof_90 ι v, hvSImpl⟩ : S) = x := Subtype.ext hvImpl
  have key : g v = polynomialInProof_2 ι S f x := by
    have h := congrArg (fun F => F ⟨v, hvSImpl⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show polynomialInProof_2 ι S f ⟨subgroupInProof_90 ι v, hvSImpl⟩ = polynomialInProof_2 ι S f x
    rw [hXEqDivMulCancel]
  have hCLeHi : ∀ i, aevalIdentity_3 (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [aevalIdentity_3, v, h]
    · simp [aevalIdentity_3, v, h]
  calc (f x : ℂ) = aevalIdentity_3 (polynomialInProof_2 ι S f x) := (aevalIdentityEqZ_5 _ (subtypeUnitsMulSelfEq ι S f x)).symm
    _ = aevalIdentity_3 (g v) := by rw [key]
    _ = aevalIdentity_3 (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, aevalIdentity_3 (v i * g (fun j => if i = j then 1 else 0)) := aevalIdentityIdentity_123 ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), aevalIdentity_3 (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases cIdentity_60 (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [aevalIdentity_3]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => hCLeHi i)

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
