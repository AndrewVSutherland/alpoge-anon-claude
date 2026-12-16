import P.CurvesOverFunctionFields.FieldOfModuli.Lift

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Arithmetic.FunctionFieldCurves EquivDerivationTheory

theorem coprimeCoprimeAddSelfRight : ArithmeticSubringConditionCondition_13 := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, hplImpl, hgen, htrImpl, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := hplImpl.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.valuationEqWithZero] at h1
      omega
    · rw [he, hL.ratFunc Ω F P e he0] at h1
      omega
  obtain ⟨D, hDx⟩ := hL.frameCondition Ω F x hx0
  let X : Frame Ω F := ⟨x, D, hDx⟩
  obtain ⟨θ, hHlift_9, hHlift_10, -, -⟩ := (hP Ω F X).2
  obtain ⟨hFinrankIdentity_20, hDomRestrict_5⟩ := submoduleDerivationEqS hD Ω htrImpl
  obtain ⟨hOfInjectiveIdentity, hDomRestrict_4⟩ := finrankLeAdd hL hP hD X rfl hplImpl hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have hkerImpl := finrankBound_41 hL hP X θ hHlift_10
  have hR2Impl := finrankEqGenus_6 hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.ratFunc_5 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (submoduleDerivation_2 Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (submoduleDerivation_2 Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have hSpanGtWithLp := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have hgeqImpl : genusImpl Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (submoduleDerivation_2 Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hSpanGtWithLp]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    hgeqImpl, htrImpl, ?_⟩
  intro q hq mulIdentity_8
  by_contra hq0Impl
  have hConstantCoeffEqZero_2 : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => hq0Impl (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact hConstantCoeffEqZero_2 ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (submoduleDerivation_2 Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := liftIdentity_16 hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := mulIdentity_8 d _ d.2 hlift
  rw [hHlift_9 d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end Arithmetic.FunctionFieldCurves.FieldOfModuli
