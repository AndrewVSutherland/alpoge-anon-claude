import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Module

namespace DualFinrankEqInjectiveIffTheory

theorem qEqZero_20 {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype ι] (φ : ι → Module.Dual k V)
    (h : finrank k V = Fintype.card ι) :
    (∀ c : ι → k, ∑ i, c i • φ i = 0 → c = 0) ↔ ∀ q : V, (∀ i, φ i q = 0) → q = 0 := by
  classical
  constructor
  · intro hc q hq
    let T : (ι → k) →ₗ[k] Module.Dual k V :=
      ∑ i, (LinearMap.proj i : (ι → k) →ₗ[k] k).smulRight (φ i)
    have hT : ∀ c, T c = ∑ i, c i • φ i := by
      intro c
      simp [T, LinearMap.sum_apply]
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c h0
      exact hc c (by rw [← hT]; exact h0)
    have hdim : finrank k (ι → k) = finrank k (Module.Dual k V) := by
      rw [Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq, h]
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    rw [← Module.forall_dual_apply_eq_zero_iff k q]
    intro f
    obtain ⟨c, rfl⟩ := hsurj f
    rw [hT, LinearMap.sum_apply]
    simp [hq]
  · intro hq c hc
    let L : V →ₗ[k] (ι → k) := LinearMap.pi φ
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q h0
      exact hq q fun i => congrFun h0 i
    have hdim : finrank k V = finrank k (ι → k) := by
      rw [Module.finrank_fintype_fun_eq_card, h]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    funext j
    obtain ⟨q, hq'⟩ := hsurj (Pi.single j 1)
    have hvImpl : ∀ i, φ i q = (Pi.single j (1 : k) : ι → k) i := fun i => congrFun hq' i
    have h1 := LinearMap.congr_fun hc q
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, hvImpl, smul_eq_mul, LinearMap.zero_apply] at h1
    simpa [Pi.single_apply] using h1

end DualFinrankEqInjectiveIffTheory

open DualFinrankEqInjectiveIffTheory in
theorem coreCondition_28 : CoreCondition_8 := by
  intro hL hP k F _ _ _ _ X ι _ d a hg hcard hlift
  obtain ⟨_, θ, mulIdentity_8, hflatImpl, -, -⟩ := hP k F X
  have : FiniteDimensional k (X.R 2 0) := hL.ratFunc_5 k F _
  have hdegImpl : 2 * (genusImpl k F : ℤ) - 2 < ((2 : ℤ) • X.K + 0).asIdealEqP := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 k F X]
    omega
  have hdim : finrank k (X.R 2 0) = Fintype.card ι := by
    have h1 : (finrank k (X.R 2 0) : ℤ) = ((2 : ℤ) • X.K + 0).asIdealEqP + 1 - genusImpl k F :=
      hL.ratFunc_10 k F _ hdegImpl
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 k F X] at h1
    omega
  have key := qEqZero_20 (fun i => θ (d i)) hdim
  have hθ : ∀ c : ι → k, θ (∑ i, c i • d i) = ∑ i, c i • θ (d i) := by
    intro c
    simp
  constructor
  · intro h q hq hz
    have hc : ∀ c : ι → k, ∑ i, c i • θ (d i) = 0 → c = 0 := fun c hc =>
      h c ((hflatImpl _).mp (by rw [hθ]; exact hc))
    have h0 := key.mp hc ⟨q, hq⟩ fun i => (mulIdentity_8 (d i) (a i) (hlift i) ⟨q, hq⟩).symm.trans (hz i)
    exact congrArg Subtype.val h0
  · intro h c hc
    refine key.mpr (fun q hz => Subtype.ext (h q.1 q.2 fun i => ?_)) c ?_
    · exact (mulIdentity_8 (d i) (a i) (hlift i) q).trans (hz i)
    · rw [← hθ]
      exact (hflatImpl _).mpr hc

end Arithmetic.FunctionFieldCurves.FieldOfModuli
