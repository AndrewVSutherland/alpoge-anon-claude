import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open DirectSum HomogeneousLocalization Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def submoduleInProof_337 (Y : Model k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev SubmoduleCarrier (Y : Model k K) : Type := ⨁ d : ℕ, ↥(submoduleInProof_337 Y ^ d)

def addLeSubmodule (Y : Model k K) (d : ℕ) : Submodule k (SubmoduleCarrier Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(submoduleInProof_337 Y ^ d)) d)

variable (Y : Model k K)

lemma directSumMembership (d : ℕ) (v : ↥(submoduleInProof_337 Y ^ d)) : DirectSum.of _ d v ∈ addLeSubmodule Y d :=
  ⟨v, rfl⟩

instance instGradedMonoid : SetLike.GradedMonoid (addLeSubmodule Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(submoduleInProof_337 Y ^ d)) a b).symm⟩

def mvPowerSeriesIdentity : SubmoduleCarrier Y →+ ⨁ d, addLeSubmodule Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(addLeSubmodule Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(submoduleInProof_337 Y ^ d)) d)).toAddMonoidHom

lemma directSumIdentity (d : ℕ) (v : ↥(submoduleInProof_337 Y ^ d)) :
    mvPowerSeriesIdentity Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(addLeSubmodule Y d)) d ⟨_, directSumMembership Y d v⟩ := by
  simp [mvPowerSeriesIdentity]
  rfl

instance instDirectSumDecomposition : DirectSum.Decomposition (addLeSubmodule Y) where
  decompose' := mvPowerSeriesIdentity Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [directSumIdentity]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact directSumIdentity Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance instGradedRing : GradedRing (addLeSubmodule Y) where

lemma aEqDirectSum {d : ℕ} {a : SubmoduleCarrier Y} (ha : a ∈ addLeSubmodule Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def valueImpl : SubmoduleCarrier Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => submoduleInProof_337 Y ^ d)

@[simp] lemma valueEqV (d : ℕ) (v : ↥(submoduleInProof_337 Y ^ d)) : valueImpl Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma aEqZero_21 {d : ℕ} {a : SubmoduleCarrier Y} (ha : a ∈ addLeSubmodule Y d) (h : valueImpl Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := aEqDirectSum Y ha
  rw [valueEqV] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma submoduleMembership_137 (b : Fin (Y.M + 1)) : Y.x b ∈ submoduleInProof_337 Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def coordImpl (b : Fin (Y.M + 1)) : SubmoduleCarrier Y := DirectSum.of _ 1 ⟨Y.x b, submoduleMembership_137 Y b⟩

lemma coord_mem (b : Fin (Y.M + 1)) : coordImpl Y b ∈ addLeSubmodule Y 1 := directSumMembership Y 1 _

@[simp] lemma valueIdentity_33 (b : Fin (Y.M + 1)) : valueImpl Y (coordImpl Y b) = Y.x b := valueEqV Y 1 _

end Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory
