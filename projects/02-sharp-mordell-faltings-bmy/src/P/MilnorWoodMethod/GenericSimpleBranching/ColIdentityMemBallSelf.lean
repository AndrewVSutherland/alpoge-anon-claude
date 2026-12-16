import P.MilnorWoodMethod.GenericSimpleBranching.CoeffConditionGePow
import P.MilnorWoodMethod.GenericSimpleBranching.XIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem colIdentityMemBallSelf : FramesCondition_3 := by
  intro cl existsCastSubmatrix dl colIdentity optionEquivLeftEqPolynomial fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := existsCastSubmatrix.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : CoeffConditionCondition φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.bGt existsCastSubmatrix hA
  obtain ⟨hB₀, hc⟩ := algebraMapMembership_21 existsCastSubmatrix dl colIdentity hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, tendstoInProof_16⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have hNeInProof : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, algebraMapEqHahnSeries_2, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ arithmeticInProof_45 _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact coeffConditionGePow existsCastSubmatrix optionEquivLeftEqPolynomial hA hB₀ i (pow_ne_zero g hNeInProof) hc fun x hx x' hx' =>
    xIdentity_93 dl colIdentity i hB₀ hn hk hu (fun z => b (0, z)) h tendstoInProof_16 hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end Arithmetic.MilnorWood.PointedCurveAlgebra
