module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

open NumberField

private theorem oneIdentity_330 {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (γ : ι → Kˣ)
    (hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite)
    {v : FinitePlace K} (hvImpl : v ∉ hfin.toFinset) (i : ι) : v (γ i : K) = 1 := by
  by_contra h
  exact hvImpl (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩))

theorem mulSupportFinitePlace_3 : NumberFieldFinitePlaceCondition_35 := by
  intro K _ _ ι _ γ
  classical
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  refine ⟨hfin.toFinset, fun e => ⟨Units.ne_zero _, fun v hvImpl => ?_⟩⟩
  have h1 := oneIdentity_330 γ hfin hvImpl
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, h1, one_zpow,
    Finset.prod_const_one]

end Arithmetic.Roth.Subspace
