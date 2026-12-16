module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
public import Mathlib.RingTheory.Localization.BaseChange

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def submonoidChart (y : ι → K) (c : ι) : Submonoid (chartImpl B y c) :=
  Submonoid.closure (Set.range fun a => (⟨y a / y c, chartMembership y a c⟩ : chartImpl B y c))

private theorem algebraMapMemChart {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {z : K}
    (hz : z ∈ submoduleLeSum B y) : ∃ s ∈ submonoidChart (B := B) y c, (s : K) * z ∈ chartImpl B y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨⟨y b / y c, chartMembership y b c⟩, Submonoid.subset_closure ⟨b, rfl⟩, ?_⟩
    convert chartMembership (B := B) y a c using 1
    field_simp [hy b, hy c]
  | algebraMap b =>
    exact ⟨1, one_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem s'.2 h) (mul_mem s.2 h') using 1
    push_cast
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    push_cast
    ring

private theorem toAlgebraIsLocalization {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) :
    let := (chartInProof B y c).toAlgebra
    IsLocalization (submonoidChart (B := B) y c) (submoduleLeSum B y) := by
  let := (chartInProof B y c).toAlgebra
  refine ⟨⟨fun s => ?_, fun z => ?_, fun {u v} h => ?_⟩⟩
  · have hle : submonoidChart (B := B) y c ≤
        (IsUnit.submonoid (submoduleLeSum B y)).comap (algebraMap (chartImpl B y c) (submoduleLeSum B y)) := by
      refine Submonoid.closure_le.2 ?_
      rintro _ ⟨a, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨y c / y a, subsetAdjoinMem_2 B y c a⟩, Subtype.ext ?_⟩
      change y a / y c * (y c / y a) = 1
      field_simp [hy a, hy c]
    exact hle s.2
  · obtain ⟨s, hs, h⟩ := algebraMapMemChart hy c z.2
    refine ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = s * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem toAlgebraChart : ArithmeticAbelianHeightsCondition_399 := by
  intro B K ι T _ _ _ _ _ y hy hr c
  let := (chartInProof B y c).toAlgebra
  have : IsScalarTower B (chartImpl B y c) (submoduleLeSum B y) :=
    .of_algebraMap_eq fun b => ((chartInProof B y c).commutes b).symm
  have := toAlgebraIsLocalization (B := B) hy c
  let : Algebra (T ⊗[B] chartImpl B y c) (T ⊗[B] submoduleLeSum B y) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y c)).toAlgebra
  have : IsScalarTower T (T ⊗[B] chartImpl B y c) (T ⊗[B] submoduleLeSum B y) :=
    .of_algebraMap_eq fun t => by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right B T (submonoidChart (B := B) y c)
    (submoduleLeSum B y) (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine IsLocalization.injective (T ⊗[B] submoduleLeSum B y) (M := (submonoidChart y c).map
    (Algebra.TensorProduct.includeRight (R := B) (A := T))) ?_
  refine Submonoid.map_le_iff_le_comap.2 (Submonoid.closure_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact hr a c

end Arithmetic.AbelianHeights.MinorPatches
