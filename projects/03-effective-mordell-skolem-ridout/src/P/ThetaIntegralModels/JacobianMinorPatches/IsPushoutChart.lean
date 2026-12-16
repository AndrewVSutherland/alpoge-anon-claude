module
public import P.ThetaIntegralModels.JacobianMinorPatches.SubmonoidIsLocalizationCondition
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem tMemChart_2 {t : K} (ht : t ∈ chartImpl A y c) : t ∈ chartImpl B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (chartMembership y a c)

private abbrev chartInProof_5 : Algebra (chartImpl A y c) (chartImpl B y c) :=
  ((chartImpl A y c).val.toRingHom.codRestrict (chartImpl B y c)
    fun t => tMemChart_2 y c t.2).toAlgebra

attribute [local instance] chartInProof_5

private theorem algebraMapEqT_4 (t : chartImpl A y c) :
    ((algebraMap (chartImpl A y c) (chartImpl B y c) t : chartImpl B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (chartImpl A y c) (chartImpl B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [algebraMapEqT_4])

private theorem algebraMapMemChart {z : K} (hz : z ∈ chartImpl B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ chartImpl A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using chartMembership y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem isLocalizationAlgebraMapSubmonoid_2 :
    IsLocalization (Algebra.algebraMapSubmonoid (chartImpl A y c) M) (chartImpl B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := algebraMapMemChart M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [algebraMapEqT_4, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [algebraMapEqT_4, algebraMapEqT_4] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem isPushoutChart : SubmonoidIsLocalizationCondition_8 := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := isLocalizationAlgebraMapSubmonoid_2 (B := B) M y c
  have : Algebra.IsPushout A B (chartImpl A y c) (chartImpl B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, algebraMapEqT_4]⟩

end Arithmetic.AbelianHeights.MinorPatches
