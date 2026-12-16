import Mathlib
import P.PureShimuraVarieties.LieLattices.Std

set_option autoImplicit false

namespace PureShimura.ChevalleyGroups
open Matrix

variable {n : ℕ} (L : LieLattice n)

theorem sumIdentity_537 (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem addIdentity_1110 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [sumIdentity_537, add_mul, Finset.sum_add_distrib]

theorem sumIdentityMulSumEq (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [sumIdentity_537, Finset.mul_sum, mul_assoc]

theorem valueEqZero_1003 (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, sumIdentity_537, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem castInProof_73 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem mulIdentity_946 (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [castInProof_73, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sumIdentity_537, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem addIdentity_1186 (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [addIdentity_1110, add_mulVec]

theorem addIdentity_1019 (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← mulIdentity_946, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def SubalgebraCarrier_2 (_L : LieLattice n) : Type := Fin n → ℚ

instance : AddCommGroup (SubalgebraCarrier_2 L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (SubalgebraCarrier_2 L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (SubalgebraCarrier_2 L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (SubalgebraCarrier_2 L) where
  __ := (inferInstance : AddCommGroup (SubalgebraCarrier_2 L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := addIdentity_1186 L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := valueEqZero_1003 L x
  leibniz_lie x y z := addIdentity_1019 L x y z

instance : LieAlgebra ℚ (SubalgebraCarrier_2 L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem subalgebraEq (x y : SubalgebraCarrier_2 L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix

noncomputable section
variable {n : ℕ} (L : LieLattice n)

theorem lieModuleToEnd_2 (x v : SubalgebraCarrier_2 L) :
    LieModule.toEnd ℚ (SubalgebraCarrier_2 L) (SubalgebraCarrier_2 L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def basisInProof_12 : Module.Basis (Fin n) ℚ (SubalgebraCarrier_2 L) := Pi.basisFun ℚ (Fin n)

theorem singleIdentity_115 (j : Fin n) : (basisInProof_12 L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem basisReprInProof (v : SubalgebraCarrier_2 L) (i : Fin n) : (basisInProof_12 L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem linearMapIdentity_41 (x : SubalgebraCarrier_2 L) :
    LinearMap.toMatrix (basisInProof_12 L) (basisInProof_12 L) (LieModule.toEnd ℚ (SubalgebraCarrier_2 L) (SubalgebraCarrier_2 L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, basisReprInProof, lieModuleToEnd_2, singleIdentity_115]
  simp [mulVec_single]

theorem killingFormEqTrace_3 (x y : SubalgebraCarrier_2 L) :
    killingForm ℚ (SubalgebraCarrier_2 L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (basisInProof_12 L),
    LinearMap.toMatrix_comp (basisInProof_12 L) (basisInProof_12 L) (basisInProof_12 L), linearMapIdentity_41, linearMapIdentity_41]

theorem singleCast_6 (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [sumIdentity_537, Pi.single_apply]

theorem castTrace_3 (i j : Fin n) :
    isKillingDistinct L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [isKillingDistinct, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killingFormBasis (x : SubalgebraCarrier_2 L) (j : Fin n) :
    killingForm ℚ (SubalgebraCarrier_2 L) x (basisInProof_12 L j) = ((x : Fin n → ℚ) ᵥ* isKillingDistinct L ℚ) j := by
  rw [killingFormEqTrace_3]
  have : ad L ℚ (basisInProof_12 L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [singleIdentity_115, singleCast_6]
  rw [this]
  simp only [vecMul, dotProduct, castTrace_3]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance instLieAlgebraIsKilling [Fact ((isKillingDistinct L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (SubalgebraCarrier_2 L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have hvImpl : (x : Fin n → ℚ) ᵥ* isKillingDistinct L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← killingFormBasis]
    have h := hx (basisInProof_12 L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) hvImpl
  rw [LieSubmodule.mem_bot]
  exact h0

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n))

structure DiagIsDiagIffToLinearApplyData : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def subalgebraInProof_191 (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (DiagIsDiagIffToLinearApplyData L S)]

theorem mulEqZero_64 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : DiagIsDiagIffToLinearApplyData L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem mulIdentity_1181 (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => subalgebraInProof_191 L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, sumIdentity_537, subalgebraInProof_191]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [mulEqZero_64 L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem valueEqZero_1121 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : subalgebraInProof_191 L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : DiagIsDiagIffToLinearApplyData L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem singleIdentity_138 {i : Fin n} (j : Fin n) : subalgebraInProof_191 L j (Pi.single i 1) = L.c i j j := by
  simp [subalgebraInProof_191, Pi.single_apply]

def lieSubalgebra_12 : LieSubalgebra ℚ (SubalgebraCarrier_2 L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (mulIdentity_1181 L S x y hx) j
    refine e.trans ?_
    show subalgebraInProof_191 L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem valueEqZero_1262 (x : SubalgebraCarrier_2 L) : x ∈ lieSubalgebra_12 L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem basisMemLieSubalgebra {i : Fin n} (hi : i ∈ S) : basisInProof_12 L i ∈ lieSubalgebra_12 L S := by
  intro j hj
  rw [singleIdentity_115, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem valueEqZero_1077 (x y : SubalgebraCarrier_2 L) (hx : x ∈ lieSubalgebra_12 L S) (hy : y ∈ lieSubalgebra_12 L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (mulIdentity_1181 L S x y hx) j
  refine e.trans ?_
  show subalgebraInProof_191 L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [valueEqZero_1121 L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance instIsLieAbelianLieSubalgebra : IsLieAbelian (lieSubalgebra_12 L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact valueEqZero_1077 L S x y x.2 y.2

instance instLieSubalgebraIsCartanSubalgebra : (lieSubalgebra_12 L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have hNeInProof : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : DiagIsDiagIffToLinearApplyData L S).iff j).2 h)
    push_neg at hNeInProof
    obtain ⟨i, hi, hc⟩ := hNeInProof
    have hm := basisMemLieSubalgebra L S hi
    have h1 : ⁅basisInProof_12 L i, x⁆ ∈ lieSubalgebra_12 L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (basisInProof_12 L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (mulIdentity_1181 L S (basisInProof_12 L i) x hm) j
    have h3 : subalgebraInProof_191 L j (basisInProof_12 L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : subalgebraInProof_191 L j (basisInProof_12 L i) = L.c i j j := by rw [singleIdentity_115]; exact singleIdentity_138 L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem uEqV_24 (u v : SubalgebraCarrier_2 L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem lieModuleToEnd (x : lieSubalgebra_12 L S) (v : SubalgebraCarrier_2 L) (k : Fin n) :
    (LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x v : Fin n → ℚ) k = subalgebraInProof_191 L k (x : SubalgebraCarrier_2 L) * (v : Fin n → ℚ) k :=
  congrFun (mulIdentity_1181 L S (x : SubalgebraCarrier_2 L) v x.2) k

theorem lieModuleEqZero (x : lieSubalgebra_12 L S) (j : Fin n) :
    (LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) • 1) (basisInProof_12 L j) = 0 := by
  apply uEqV_24; intro k
  have e := lieModuleToEnd L S x (basisInProof_12 L j) k
  have e2 : ((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) • 1) (basisInProof_12 L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x (basisInProof_12 L j) : Fin n → ℚ) k -
        subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) * (basisInProof_12 L j : Fin n → ℚ) k := rfl
  rw [e2, e, singleIdentity_115]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance instLieModuleIsTriangularizable : LieModule.IsTriangularizable ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (basisInProof_12 L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact lieModuleEqZero L S x j⟩

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n)) [Fact (DiagIsDiagIffToLinearApplyData L S)]

theorem lieModuleToEnd_3 (x : lieSubalgebra_12 L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : SubalgebraCarrier_2 L) :
    (((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - c • 1)
        (((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x
          (((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) x - c • 1) ^ k) v : SubalgebraCarrier_2 L) : Fin n → ℚ) j := rfl
    rw [e2, lieModuleToEnd, ih, pow_succ]
    ring

theorem lieModuleMemGenWeightSpaceEq (χ : lieSubalgebra_12 L S → ℚ) (v : SubalgebraCarrier_2 L) (hvImpl : v ∈ LieModule.genWeightSpace (SubalgebraCarrier_2 L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : lieSubalgebra_12 L S) : χ x = subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hvImpl x
  have h := lieModuleToEnd_3 L S x (χ x) j k v
  rw [hk] at h
  have h0 : (subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra hNeInProof
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm hNeInProof))) hj) h0

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n)) [Fact (DiagIsDiagIffToLinearApplyData L S)]

theorem basisMemLieModule (j : Fin n) :
    basisInProof_12 L j ∈ LieModule.genWeightSpace (SubalgebraCarrier_2 L) (fun x : lieSubalgebra_12 L S => subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact lieModuleEqZero L S x j⟩

theorem basisNeZero (j : Fin n) : basisInProof_12 L j ≠ 0 := (basisInProof_12 L).ne_zero j

def lieModuleWeight (j : Fin n) : LieModule.Weight ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L) :=
  ⟨fun x => subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L), fun h => by
    have := basisMemLieModule L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact basisNeZero L j this⟩

theorem subalgebraIdentity_29 (j : Fin n) (x : lieSubalgebra_12 L S) : lieModuleWeight L S j x = subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) := rfl

theorem isNonZeroInProof_2 (j : Fin n) (hj : j ∉ S) : (lieModuleWeight L S j).IsNonZero := by
  intro hz
  have hNeInProof : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : DiagIsDiagIffToLinearApplyData L S).iff j).2 h)
  push_neg at hNeInProof
  obtain ⟨i, hi, hc⟩ := hNeInProof
  have h1 := congrFun hz ⟨basisInProof_12 L i, basisMemLieSubalgebra L S hi⟩
  have h2 : subalgebraInProof_191 L j (basisInProof_12 L i) = 0 := h1
  have e : subalgebraInProof_191 L j (basisInProof_12 L i) = L.c i j j := by rw [singleIdentity_115]; exact singleIdentity_138 L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem lieSubalgebraMembership_2 (j : Fin n) (hj : j ∉ S) : lieModuleWeight L S j ∈ (lieSubalgebra_12 L S).root := by
  simpa [LieSubalgebra.root] using isNonZeroInProof_2 L S j hj

theorem existsLieModuleGenWeightSpace (ρ : LieModule.Weight ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (SubalgebraCarrier_2 L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, hvImpl, hv0Impl⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv0Impl (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := lieModuleMemGenWeightSpaceEq L S ρ v hvImpl j hj
  refine ⟨j, fun hjSImpl => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact valueEqZero_1121 L S x.2 hjSImpl

theorem iEqJ_27 [Fact ((isKillingDistinct L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : lieSubalgebra_12 L S, subalgebraInProof_191 L i (x : SubalgebraCarrier_2 L) = subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (lieModuleWeight L S i) (isNonZeroInProof_2 L S i hi)
  have auxTerm : basisInProof_12 L i ∈ LieAlgebra.rootSpace (lieSubalgebra_12 L S) (lieModuleWeight L S i) := basisMemLieModule L S i
  have measurableGtMvPolynomial : basisInProof_12 L j ∈ LieAlgebra.rootSpace (lieSubalgebra_12 L S) (lieModuleWeight L S i) := by
    have := basisMemLieModule L S j
    have e : (fun x : lieSubalgebra_12 L S => subalgebraInProof_191 L j (x : SubalgebraCarrier_2 L)) = (lieModuleWeight L S i : lieSubalgebra_12 L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨basisInProof_12 L i, auxTerm⟩ : LieAlgebra.rootSpace (lieSubalgebra_12 L S) (lieModuleWeight L S i)) ≠ 0 := fun h =>
    basisNeZero L i (congrArg (fun w : LieAlgebra.rootSpace (lieSubalgebra_12 L S) (lieModuleWeight L S i) => (w : SubalgebraCarrier_2 L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨basisInProof_12 L j, measurableGtMvPolynomial⟩
  have h3 : c * (basisInProof_12 L i : Fin n → ℚ) j = (basisInProof_12 L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (lieSubalgebra_12 L S) (lieModuleWeight L S i) => ((w : SubalgebraCarrier_2 L) : Fin n → ℚ) j) hc
  rw [singleIdentity_115, singleIdentity_115] at h3
  by_contra hNeInProof
  simp [Pi.single_apply, Ne.symm hNeInProof] at h3

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n)) [Fact (DiagIsDiagIffToLinearApplyData L S)] [Fact ((isKillingDistinct L ℚ).det ≠ 0)]

abbrev lieAlgebraIsKilling_7 := LieAlgebra.IsKilling.rootSystem (lieSubalgebra_12 L S)

variable (b : (lieAlgebraIsKilling_7 L S).Base)

theorem linearIndependentGtRoot : LinearIndependent ℚ (fun i : b.support => (lieAlgebraIsKilling_7 L S).root i) := b.linearIndepOn_root

theorem toLinearEqZero (χ : LieModule.Weight ℚ (lieSubalgebra_12 L S) (SubalgebraCarrier_2 L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem topLeSubmodule_6 : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (lieAlgebraIsKilling_7 L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := lieSubalgebra_12 L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have hclImpl : ∀ φ ∈ AddSubmonoid.closure ((lieAlgebraIsKilling_7 L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (lieAlgebraIsKilling_7 L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (lieAlgebraIsKilling_7 L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (lieSubalgebra_12 L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (lieAlgebraIsKilling_7 L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact hclImpl _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (hclImpl _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, toLinearEqZero L S χ hχ]
    exact Submodule.zero_mem _

def basisSupport : Module.Basis b.support ℚ (Module.Dual ℚ (lieSubalgebra_12 L S)) :=
  Module.Basis.mk (linearIndependentGtRoot L S b) (topLeSubmodule_6 L S b)

theorem basisSupportEqRoot (i : b.support) : basisSupport L S b i = (lieAlgebraIsKilling_7 L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem basisSupportEqM (φ : Module.Dual ℚ (lieSubalgebra_12 L S)) (hφ : φ ∈ AddSubmonoid.closure ((lieAlgebraIsKilling_7 L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (basisSupport L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← basisSupportEqRoot L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem basisSupportIdentity (j : Fin n) :
    (∀ k, ∃ m : ℕ, (basisSupport L S b).repr (lieModuleWeight L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (basisSupport L S b).repr (lieModuleWeight L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (lieModuleWeight L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact valueEqZero_1121 L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (lieAlgebraIsKilling_7 L S).root ⟨lieModuleWeight L S j, lieSubalgebraMembership_2 L S j hj⟩ = (lieModuleWeight L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨lieModuleWeight L S j, lieSubalgebraMembership_2 L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (basisSupportEqM L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := basisSupportEqM L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n)) [Fact (DiagIsDiagIffToLinearApplyData L S)]

theorem addIdentity_731 {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : DiagIsDiagIffToLinearApplyData L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have e3Impl : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, e3Impl] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem addIdentity_863 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    subalgebraInProof_191 L k x = subalgebraInProof_191 L i x + subalgebraInProof_191 L j x := by
  simp only [subalgebraInProof_191, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [addIdentity_731 L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def lieSubalgebra_6 [DecidablePred (· ∈ S)] : lieSubalgebra_12 L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : SubalgebraCarrier_2 L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply uEqV_24
    intro j
    show (if hj : j ∈ S then ((h : SubalgebraCarrier_2 L) : Fin n → ℚ) j else 0) = ((h : SubalgebraCarrier_2 L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem finrankEqUniv [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (lieSubalgebra_12 L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(lieSubalgebra_6 L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end PureShimura.ChevalleyGroups

namespace PureShimura.ChevalleyGroups
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice n) (S : Set (Fin n)) [Fact (DiagIsDiagIffToLinearApplyData L S)] [Fact ((isKillingDistinct L ℚ).det ≠ 0)]
  (b : (lieAlgebraIsKilling_7 L S).Base)

def cardSupport : ℕ := Fintype.card b.support

def cardSupportSupport : Fin (cardSupport L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def basisSupportRepr (j : Fin n) (k : Fin (cardSupport L S b)) : ℤ :=
  ⌊(basisSupport L S b).repr (lieModuleWeight L S j).toLinear (cardSupportSupport L S b k)⌋

theorem basisSupportIdentity_2 (j : Fin n) (k : Fin (cardSupport L S b)) :
    (basisSupportRepr L S b j k : ℚ) = (basisSupport L S b).repr (lieModuleWeight L S j).toLinear (cardSupportSupport L S b k) := by
  rcases basisSupportIdentity L S b j with h | h
  · obtain ⟨m, hm⟩ := h (cardSupportSupport L S b k)
    rw [basisSupportRepr, hm]
    simp
  · obtain ⟨m, hm⟩ := h (cardSupportSupport L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [basisSupportRepr, hm, e, Int.floor_intCast]

theorem toLinearIdentity (i j : Fin n) (h : basisSupportRepr L S b i = basisSupportRepr L S b j) :
    (lieModuleWeight L S i).toLinear = (lieModuleWeight L S j).toLinear := by
  apply (basisSupport L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (cardSupportSupport L S b).surjective k
  rw [← basisSupportIdentity_2, ← basisSupportIdentity_2, h]

theorem toLinearIff (j : Fin n) : (lieModuleWeight L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : DiagIsDiagIffToLinearApplyData L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨basisInProof_12 L m, basisMemLieSubalgebra L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : subalgebraInProof_191 L j (basisInProof_12 L m) = 0 := h1
    have e : subalgebraInProof_191 L j (basisInProof_12 L m) = L.c m j j := by rw [singleIdentity_115]; exact singleIdentity_138 L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact valueEqZero_1121 L S x.2 hj

theorem iffBasisSupportRepr (j : Fin n) : basisSupportRepr L S b j = 0 ↔ j ∈ S := by
  rw [← toLinearIff L S j]
  constructor
  · intro h
    apply (basisSupport L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (cardSupportSupport L S b).surjective k
    rw [← basisSupportIdentity_2, h]
    simp
  · intro h
    funext k
    have := basisSupportIdentity_2 L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def cardSupport_2 : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n (cardSupport L S b) where
  L := L
  wt := basisSupportRepr L S b
  grImpl i j k h := by
    funext k'
    have e : (lieModuleWeight L S k).toLinear = (lieModuleWeight L S i).toLinear + (lieModuleWeight L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact addIdentity_863 L S x.2 h
    have := basisSupportIdentity_2 L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← basisSupportIdentity_2, ← basisSupportIdentity_2] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h hNeInProof := by
    have hi : i ∉ S := fun hi => hNeInProof ((iffBasisSupportRepr L S b i).2 hi)
    refine iEqJ_27 L S i j hi fun x => ?_
    have := LinearMap.congr_fun (toLinearIdentity L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  isCartanSubalgebraInProof i j h := by
    have hi : i ∈ S := (iffBasisSupportRepr L S b i).1 h
    have hd := (Fact.out : DiagIsDiagIffToLinearApplyData L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [singleCast_6]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem stdCardSupport (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (cardSupport_2 L S b) where
  isKillingDistinct := (Fact.out : (isKillingDistinct L ℚ).det ≠ 0)
  expIdentity i hi := by
    have e : ad (cardSupport_2 L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [singleCast_6]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra hNeInProof
          apply hi
          have hg := (cardSupport_2 L S b).grImpl i a a hNeInProof
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := cardSupportSupport L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := existsLieModuleGenWeightSpace L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (lieModuleWeight L S j).toLinear = basisSupport L S b ρ := by
        rw [basisSupportEqRoot]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := basisSupportIdentity_2 L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show basisSupportRepr L S b j k' = (Pi.single k (1 : ℤ) : Fin (cardSupport L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((cardSupportSupport L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases basisSupportIdentity L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (cardSupportSupport L S b k)
        have h2 : (basisSupportRepr L S b i k : ℚ) = m := (basisSupportIdentity_2 L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ basisSupportRepr L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ basisSupportRepr L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (cardSupportSupport L S b k)
        have h2 : (basisSupportRepr L S b i k : ℚ) = -m := (basisSupportIdentity_2 L S b i k).trans hm
        have h3 : (basisSupportRepr L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show basisSupportRepr L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = cardSupport L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← finrankEqUniv L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (basisSupport L S b)]
      rfl
    exact hcard _ (iffBasisSupportRepr L S b)

end

theorem hdiagHaveI : LieDetCondition := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (DiagIsDiagIffToLinearApplyData L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((isKillingDistinct L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (lieAlgebraIsKilling_7 L S)
  exact ⟨cardSupport L S b, cardSupport_2 L S b, rfl, stdCardSupport L S b hc⟩

end PureShimura.ChevalleyGroups
