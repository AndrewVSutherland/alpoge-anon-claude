module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationIdentityEqZero

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem integrableGtStep_3 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (c : SaturatedFiltration M) (f : SaturatedFamily M → ℝ) (htop : f (SaturatedFamily.const ⊤) = 0)
    (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hTopEqBy_2 : ∀ 𝔟 : SaturatedFamily M, 𝔟 ≤ SaturatedFamily.const ⊤ := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop]; exact le_top
  have hConstIdentity_2 : ∀ 𝔟 : SaturatedFamily M, SaturatedFamily.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2]; exact bot_le
  have hzeroImpl : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (hTopEqBy_2 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedFamily.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (hConstIdentity_2 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, hzeroImpl a ha, norm_zero]

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem integrableGtValuationIdentity (c : SaturatedFiltration M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.valuationIdentity (c.step a) x q :=
  integrableGtStep_3 c (fun 𝔟 => Z.valuationIdentity 𝔟 x q) (Z.valuationIdentityEqZero_9 x q) (Z.valuationIdentityEqZero_6 x q)

theorem valueNonneg_38 (c : SaturatedFiltration M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : 0 ≤ Z.ValuationLamCondition c x q :=
  MeasureTheory.integral_nonneg fun a => Z.vAddIffValuation (c.deg a) x q

theorem monotoneGt (c : SaturatedFiltration M) (x : OnePoint (AlgebraicClosureZMod P)) : Monotone fun q => Z.ValuationLamCondition c x q := fun _ _ hMulEqLinearCombination =>
  MeasureTheory.integral_mono (Z.integrableGtValuationIdentity c x _) (Z.integrableGtValuationIdentity c x _)
    fun a => Z.monotoneGtValuationIdentity (c.deg a) x hMulEqLinearCombination

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
