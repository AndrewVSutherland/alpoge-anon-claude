module
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_34
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.Variety Arithmetic.V Module

variable {k : Type} [Field k] {V : Variety k}

variable (A : V.Divisor)

theorem zeroMulLocalRing (m : ℕ) : A.WittVectorMvPolynomialCondition m 0 := fun x => by
  rw [zero_mul]
  exact (localRingImpl x).zero_mem

theorem addMulLocalRing {m : ℕ} {f g : V.K} (hf : A.WittVectorMvPolynomialCondition m f) (hg : A.WittVectorMvPolynomialCondition m g) : A.WittVectorMvPolynomialCondition m (f + g) := fun x => by
  rw [add_mul]
  exact (localRingImpl x).add_mem (hf x) (hg x)

theorem smulDefMulAssoc {m : ℕ} (c : k) {f : V.K} (hf : A.WittVectorMvPolynomialCondition m f) : A.WittVectorMvPolynomialCondition m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (localRingImpl x).mul_mem (regAtAlgebraMap x c) (hf x)

theorem powAddMulMulMulComm {m m' : ℕ} {f g : V.K} (hf : A.WittVectorMvPolynomialCondition m f) (hg : A.WittVectorMvPolynomialCondition m' g) :
    A.WittVectorMvPolynomialCondition (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (localRingImpl x).mul_mem (hf x) (hg x)

def specialisesLeLogHeight (m : ℕ) : Submodule k V.K where
  carrier := {f | A.WittVectorMvPolynomialCondition m f}
  add_mem' := addMulLocalRing A
  zero_mem' := zeroMulLocalRing A m
  smul_mem' c _ hf := smulDefMulAssoc A c hf

theorem submoduleIdentity_155 (m : ℕ) : Submodule.span k {f | A.WittVectorMvPolynomialCondition m f} = specialisesLeLogHeight A m :=
  Submodule.span_eq (specialisesLeLogHeight A m)

theorem existsAndEventuallyFilter (hA : A.AtTopDimCondition) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.WittVectorMvPolynomialCondition m f := by
  obtain ⟨c, hc, evalIdentity_510⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (evalIdentity_510.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have hpowImpl : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.WittVectorMvPolynomialCondition m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos hpowImpl)) hm
  rw [submoduleIdentity_155] at hpos
  have hNeInProof : specialisesLeLogHeight A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  exact ⟨m, hm1, f, rEqZero, hf⟩

def intermediateFieldInProof_29 : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.WittVectorMvPolynomialCondition m s ∧ A.WittVectorMvPolynomialCondition m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem intermediateFieldMembership_4 {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.WittVectorMvPolynomialCondition m s) (hs' : A.WittVectorMvPolynomialCondition m s')
    (h0 : s' ≠ 0) : s / s' ∈ intermediateFieldInProof_29 A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end Arithmetic.CompleteVarieties.ArithmeticCondition_34
