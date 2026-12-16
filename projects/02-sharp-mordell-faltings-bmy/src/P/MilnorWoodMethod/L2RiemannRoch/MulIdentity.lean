import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace memInterIffMemPreimage

variable {X : Type}

def valueEqZero_7 (s : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

def mulIdentity_44 (s : Set X) : valueEqZero_7 s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  exact
    { toFun := fun f x => f.1 x
      invFun := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by
        intro x hx
        simp [hx]⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp only [hx, dite_false]
          exact (f.2 x hx).symm
      right_inv := by
        intro g
        funext x
        simp }

theorem finrankEqNcard_3 (s : Set X) (hs : s.Finite) : Module.finrank ℂ (valueEqZero_7 s) = s.ncard := by
  have := hs.fintype
  rw [(mulIdentity_44 s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end memInterIffMemPreimage

theorem memInterIffMemPreimage : ModelConditionCondition_2 := by
  intro _ X _ U φ hU
  have hSLeUniv : ∀ ξ, U.detLogIff ξ = U.Ω := by
    intro ξ
    ext x
    simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [hSLeUniv] at this
  have hadj : U.countableLeIntermediateField φ = (memInterIffMemPreimage.valueEqZero_7 U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
        have hconst : ∀ ξ : Space 0, (∑' x : U.detLogIff ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.detLogIff 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.detLogIff 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have hdegImpl : U.asIdealEqP = U.Ω.ncard := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.asIdealEqP
    simp_rw [hSLeUniv]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, memInterIffMemPreimage.finrankEqNcard_3 _ hfin, hdegImpl]

end Arithmetic.MilnorWood.CountImpl
