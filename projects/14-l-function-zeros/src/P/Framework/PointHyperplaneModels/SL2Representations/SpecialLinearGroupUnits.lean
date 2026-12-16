module
public import P.Framework.PointHyperplaneModels.SL2Representations.AddLeMax
public import P.Framework.PointHyperplaneModels.SL2Representations.GeneralPosition

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ContractIntDegreeNegTheory
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def unitsPush (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem unitsPushEqPush (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (unitsPush A φ z).1 = push A φ z.1 := rfl
@[simp] theorem algebraMapIdentity_75 (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem SubmoduleLiftCondition.zIdentity_32 (hP : SubmoduleLiftCondition K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, unitsPush A φ z = unitsPush A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← unitsPushEqPush, ← unitsPushEqPush, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPositionImpl K →ₐ[K] R) s t a b,
      push A φ (f (GeneralPositionImpl K) s t a b) =
        f R (Units.map (φ : GeneralPositionImpl K →* R) s) (Units.map (φ : GeneralPositionImpl K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPositionImpl K →ₐ[K] R) s t a b,
      push A φ (g (GeneralPositionImpl K) s t a b) =
        g R (Units.map (φ : GeneralPositionImpl K →* R) s) (Units.map (φ : GeneralPositionImpl K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := ncardEqAlgebraMap (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (haveICharZero_2.ext fun ψ => by rw [hf, hg, hK])

structure RangeSpecialLinearGroupData (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  toLinearMapRingHomInProof : ∀ a b, e (a + b) = e a * e b
  fderivEqElim : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace RangeSpecialLinearGroupData
variable (p : RangeSpecialLinearGroupData K A)

def powerSeriesEqTeichmuller (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem pushIdentity_9 (φ : P →ₐ[K] R) (α : P) : push A φ (p.powerSeriesEqTeichmuller α) = p.powerSeriesEqTeichmuller (φ α) := by
  simp [powerSeriesEqTeichmuller, map_sum]

theorem algebraMapIdentity_258 (a : K) : (p.powerSeriesEqTeichmuller (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [powerSeriesEqTeichmuller, p.fderivEqElim, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem inlConditionEq (a : K) : (p.powerSeriesEqTeichmuller a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.algebraMapIdentity_258 (R := K) a

private theorem aevalIffSumAlgEquiv : p.e 0 = 1 := by simpa using p.toLinearMapRingHomInProof 0 0

theorem oneIdentity_144 : (p.powerSeriesEqTeichmuller (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), algebraMapIdentity_258, aevalIffSumAlgEquiv]
  rfl

theorem addEqMul_47 [Infinite K] (a b : R) : (p.powerSeriesEqTeichmuller (a + b) : R ⊗[K] A) = p.powerSeriesEqTeichmuller a * p.powerSeriesEqTeichmuller b :=
  transfer (fun _ _ _ _ _ a b => p.powerSeriesEqTeichmuller (a + b)) (fun _ _ _ _ _ a b => p.powerSeriesEqTeichmuller a * p.powerSeriesEqTeichmuller b)
    (fun _ _ _ φ _ _ a b => by rw [pushIdentity_9, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, pushIdentity_9, pushIdentity_9])
    (fun _ _ a b => by
      rw [inlConditionEq, inlConditionEq, inlConditionEq, p.toLinearMapRingHomInProof, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def mvPolynomialIdentity [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.powerSeriesEqTeichmuller α, p.powerSeriesEqTeichmuller (-α), by rw [← p.addEqMul_47, add_neg_cancel, p.oneIdentity_144],
    by rw [← p.addEqMul_47, neg_add_cancel, p.oneIdentity_144]⟩

variable [Infinite K]
@[simp] theorem isUnitUnitsEq (α : R) : (p.mvPolynomialIdentity α).1 = p.powerSeriesEqTeichmuller α := rfl
theorem isUnitInProof_6 (a b : R) : p.mvPolynomialIdentity (a + b) = p.mvPolynomialIdentity a * p.mvPolynomialIdentity b := Units.ext (p.addEqMul_47 a b)
theorem unitsPushIdentity (φ : P →ₐ[K] R) (α : P) : unitsPush A φ (p.mvPolynomialIdentity α) = p.mvPolynomialIdentity (φ α) :=
  Units.ext (by rw [unitsPushEqPush, isUnitUnitsEq, isUnitUnitsEq, pushIdentity_9])
theorem algebraMapEqConst_2 (a : K) : p.mvPolynomialIdentity (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [isUnitUnitsEq, algebraMapIdentity_75, algebraMapIdentity_258])
theorem constIdentity_9 (a : K) : p.mvPolynomialIdentity a = const K (p.e a) :=
  Units.ext (by rw [isUnitUnitsEq, algebraMapIdentity_75, inlConditionEq])
end RangeSpecialLinearGroupData

def inlCondition_10 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem inlConditionIdentity_2 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    addLeMax_2 u v t = inlCondition_10 u v t := by
  simp [addLeMax_2, inlCondition_10]

theorem gEqH_2 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem matrixIdentity_454 (a : R) : (specialLinearGroup_3 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem matrixIdentity_467 (a : R) : (specialLinearGroup a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrixIdentity_614 (t : Rˣ) :
    (specialLinearGroup_2 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem specialLinearGroupEqMatrix (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem addEqMul_23 (a b : R) : specialLinearGroup_3 (a + b) = specialLinearGroup_3 a * specialLinearGroup_3 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, matrixIdentity_454]

theorem addEqMul_18 (a b : R) : specialLinearGroup (a + b) = specialLinearGroup a * specialLinearGroup b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, matrixIdentity_467, add_comm]

theorem specialLinearGroupIdentity (f : P →+* R) (a : P) : SpecialLinearGroup.map f (specialLinearGroup_3 a) = specialLinearGroup_3 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixIdentity_454, SpecialLinearGroup.map_apply_coe]

theorem specialLinearGroupIdentity_2 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (specialLinearGroup a) = specialLinearGroup (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixIdentity_467, SpecialLinearGroup.map_apply_coe]

theorem specialLinearGroupIdentity_4 (t : Rˣ) :
    ((inlCondition_10 specialLinearGroup_3 specialLinearGroup t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inlCondition_10, specialLinearGroupEqMatrix, matrixIdentity_454, matrixIdentity_467]

theorem mulEqPow_28 (t : Rˣ) (a : R) :
    inlCondition_10 specialLinearGroup_3 specialLinearGroup t * specialLinearGroup_3 a = specialLinearGroup (-a * (t⁻¹ : Rˣ) ^ 2) * inlCondition_10 specialLinearGroup_3 specialLinearGroup t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, specialLinearGroupIdentity_4, matrixIdentity_454, matrixIdentity_467]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem mulEqPow_31 (t : Rˣ) (b : R) :
    inlCondition_10 specialLinearGroup_3 specialLinearGroup t * specialLinearGroup b = specialLinearGroup_3 (-(t ^ 2 * b)) * inlCondition_10 specialLinearGroup_3 specialLinearGroup t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, specialLinearGroupIdentity_4, matrixIdentity_454, matrixIdentity_467]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem mulIdentity_654 (t : Rˣ) : inlCondition_10 specialLinearGroup_3 specialLinearGroup t * (inlCondition_10 specialLinearGroup_3 specialLinearGroup 1)⁻¹ = specialLinearGroup_2 t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, specialLinearGroupIdentity_4, matrixIdentity_614]

theorem mulIdentity_650 (s t : Rˣ) : specialLinearGroup_2 (s * t) = specialLinearGroup_2 s * specialLinearGroup_2 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specialLinearGroupEqMatrix, matrixIdentity_614, mul_comm]

structure InlCondition (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : RangeSpecialLinearGroupData K A
  v : RangeSpecialLinearGroupData K A
  hEqInProof_16 : ∀ a, u.e a = ρ (specialLinearGroup_3 a)
  hEqInProof_19 : ∀ a, v.e a = ρ (specialLinearGroup a)

namespace InlCondition
variable [Infinite K] (r : InlCondition K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := inlCondition_10 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity t

theorem unitsPushEqUnits (φ : P →ₐ[K] R) (t : Pˣ) :
    unitsPush A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, inlCondition_10, RangeSpecialLinearGroupData.unitsPushIdentity, Units.coe_map_inv]

theorem constIdentity_8 (t : Kˣ) : r.n₀ t = const K (r.ρ (inlCondition_10 specialLinearGroup_3 specialLinearGroup t)) := by
  simp only [n₀, inlCondition_10, RangeSpecialLinearGroupData.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19, map_mul]

theorem mulEqPow_24 (t : Rˣ) (a : R) : r.n₀ t * r.u.mvPolynomialIdentity a = r.v.mvPolynomialIdentity (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.mvPolynomialIdentity a).1)
    (fun R _ _ _ t a _ => (r.v.mvPolynomialIdentity (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← unitsPushEqPush, map_mul, r.unitsPushEqUnits, r.u.unitsPushIdentity])
    (fun _ _ _ φ _ t a _ => by
      rw [← unitsPushEqPush, map_mul, r.unitsPushEqUnits, r.v.unitsPushIdentity]
      simp)
    (fun _ t a _ => by
      rw [r.constIdentity_8, r.u.constIdentity_9, r.v.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19]
      simp only [← map_mul, mulEqPow_28])
    R 1 t a 0

theorem mulEqPow_29 (t : Rˣ) (b : R) : r.n₀ t * r.v.mvPolynomialIdentity b = r.u.mvPolynomialIdentity (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.mvPolynomialIdentity b).1)
    (fun _ _ _ _ t b _ => (r.u.mvPolynomialIdentity (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← unitsPushEqPush, map_mul, r.unitsPushEqUnits, r.v.unitsPushIdentity])
    (fun _ _ _ φ _ t b _ => by
      rw [← unitsPushEqPush, map_mul, r.unitsPushEqUnits, r.u.unitsPushIdentity]
      simp)
    (fun _ t b _ => by
      rw [r.constIdentity_8, r.u.constIdentity_9, r.v.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19]
      simp only [← map_mul, mulEqPow_31])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem unitsPushEqUnits_2 (φ : P →ₐ[K] R) (t : Pˣ) :
    unitsPush A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, unitsPushEqUnits]

theorem constIdentity_11 (t : Kˣ) : r.h₀ t = const K (r.ρ (specialLinearGroup_2 t)) := by
  simp only [h₀, constIdentity_8, ← map_inv, ← map_mul, mulIdentity_654]

theorem mulIdentity_677 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← unitsPushEqPush, r.unitsPushEqUnits_2, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← unitsPushEqPush, map_mul, r.unitsPushEqUnits_2, r.unitsPushEqUnits_2])
    (fun s t _ _ => by rw [constIdentity_11, constIdentity_11, constIdentity_11, mulIdentity_650, map_mul, map_mul])
    R s t 0 0

theorem sumIdentity_134 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (specialLinearGroup_2 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← unitsPushEqPush, r.unitsPushEqUnits_2])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, pushIdentity_3, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [constIdentity_11, algebraMapIdentity_75, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem intermediateFieldEqAlgebraMap (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (specialLinearGroup_3 a) = r.u.mvPolynomialIdentity a) ∧
      (∀ b, ϱ (specialLinearGroup b) = r.v.mvPolynomialIdentity b) ∧ (∀ t, ϱ (specialLinearGroup_2 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, addLeMax_2 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity (t : F) = r.n₀ t := fun t => inlConditionIdentity_2 _ _ t
  obtain ⟨ϱ, hl, hu⟩ := existsSpecialLinearGroup (F := F) r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity r.u.isUnitInProof_6 r.v.isUnitInProof_6
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.mulEqPow_24]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.mulEqPow_29])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.mulIdentity_677 _ _).symm)
  have hd : ∀ t, ϱ (specialLinearGroup_2 t) = r.h₀ t := fun t => by
    simp [← mulIdentity_654, inlCondition_10, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (subgroupClosure (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [specialLinearGroupIdentity, hl, r.u.algebraMapEqConst_2, r.hEqInProof_16]
  · simp [specialLinearGroupIdentity_2, hu, r.v.algebraMapEqConst_2, r.hEqInProof_19]
end InlCondition
end ArithmeticProofFramework.ResidueGeometry.ContractIntDegreeNegTheory
