module
public import P.DiophantineApplications.CurveFunctionFields.IsDomainDerivationCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open scoped TensorProduct

namespace IsDomainDerivationCondition_2

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def fractionRing_7 (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem algebraMapNeZero_5 {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem fractionRingIdentity (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : fractionRing_7 δ a s = fractionRing_7 δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold fractionRing_7
  rw [div_eq_div_iff (pow_ne_zero 2 (algebraMapNeZero_5 hs)) (pow_ne_zero 2 (algebraMapNeZero_5 ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def castSuccEqLast (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  fractionRing_7 δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem algebraMapIdentity_293 (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    castSuccEqLast δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = fractionRing_7 δ a s := by
  unfold castSuccEqLast
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (algebraMapNeZero_5 hp2) (algebraMapNeZero_5 hs)] at hp
  apply fractionRingIdentity δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem algebraMapIdentity_70 (δ : Derivation k A A) (a : A) :
    castSuccEqLast δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := algebraMapIdentity_293 δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [fractionRing_7]

theorem addIdentity_309 (δ : Derivation k A A) (x y : FractionRing A) :
    castSuccEqLast δ (x + y) = castSuccEqLast δ x + castSuccEqLast δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebraMapNeZero_5 hs
  have ht' := algebraMapNeZero_5 ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, algebraMapIdentity_293 δ (mul_ne_zero hs ht), algebraMapIdentity_293 δ hs, algebraMapIdentity_293 δ ht]
  unfold fractionRing_7
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem mulEqAdd_28 (δ : Derivation k A A) (x y : FractionRing A) :
    castSuccEqLast δ (x * y) = x * castSuccEqLast δ y + y * castSuccEqLast δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebraMapNeZero_5 hs
  have ht' := algebraMapNeZero_5 ht
  have hprodImpl : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [hprodImpl, algebraMapIdentity_293 δ (mul_ne_zero hs ht), algebraMapIdentity_293 δ hs, algebraMapIdentity_293 δ ht]
  unfold fractionRing_7
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem smulDefAlgebraMapApplyEq (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    castSuccEqLast δ (c • x) = c • castSuccEqLast δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), mulEqAdd_28,
    algebraMapIdentity_70, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def derivationFractionRing (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := castSuccEqLast δ, map_add' := addIdentity_309 δ, map_smul' := smulDefAlgebraMapApplyEq δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using mulEqAdd_28 δ x y

theorem algebraMapIdentity_501 (δ : Derivation k A A) (a : A) :
    derivationFractionRing δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  algebraMapIdentity_70 δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def liftOfId (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem algebraMapIdentity_58 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    liftOfId D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [liftOfId]

theorem mulEqAdd_103 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    liftOfId D₁ D₂ (u * v) = u * liftOfId D₁ D₂ v + v * liftOfId D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ lamSubmodule h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, algebraMapIdentity_58, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def derivationInProof_93 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (liftOfId D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using mulEqAdd_103 D₁ D₂ u v

end Tensor

end IsDomainDerivationCondition_2

open IsDomainDerivationCondition_2 in
theorem derivationInProof_44 : IsDomainDerivationCondition_2 := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨derivationFractionRing (derivationInProof_93 D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [algebraMapIdentity_501]
    simp [derivationInProof_93, algebraMapIdentity_58]
  · rw [algebraMapIdentity_501]
    simp [derivationInProof_93, algebraMapIdentity_58]

end Arithmetic.CurveFunctionFields
