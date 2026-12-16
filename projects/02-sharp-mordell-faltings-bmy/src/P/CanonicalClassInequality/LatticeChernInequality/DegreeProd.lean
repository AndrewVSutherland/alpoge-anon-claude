import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finiteDimensionalInProof_29 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (h : SubmoduleSpanCondition_2 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨_, N, r, e, hs, _⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem finrankIdentity_71 {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
    [Module Ω V'] (g : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map g) + finrank Ω ↥(W ⊓ LinearMap.ker g) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem integralIdentityEqZero_9 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] (hd : TopologicalSpaceLogCondition L t V V V) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} (h : SubmoduleSpanCondition_2 ν ⊥) :
    integralIdentity_2 ν ⊥ = 0 := by
  obtain ⟨h1, h2⟩ := hd.parEqShift ν 0 ⊥ h
  rw [Submodule.map_bot, bot_inf_eq, sub_self] at h2
  rw [← h2]
  refine integralIdentityIdentity_11 fun b v hvImpl => ?_
  rw [(Submodule.mem_bot Ω).mp hvImpl, valueEqZero_40 (h.1 b)]
  exact (valueEqZero_40 ((Submodule.map_bot (0 : V →ₗ[Ω] V)) ▸ h1.1 b)).symm

theorem degreeProd : BaseSubCondition_2 := by
  intro hB L Ω _ _ _ t hx Y _ _ ν U u hU
  have hd := hB.2.degree L Ω t hx
  obtain ⟨hP, hNatDegreeLeN⟩ := (hd Y Y Y).prod ν ν U U hU hU
  set μ : FieldPointAbsoluteValueStrictData L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2 with hμ
  set f : Y × Y →ₗ[Ω] Y := LinearMap.fst Ω Y Y + u ∘ₗ LinearMap.snd Ω Y Y with hf
  set K : Submodule Ω (Y × Y) := U.prod U ⊓ LinearMap.ker f with hLogIdentity_4
  have hK : SubmoduleSpanCondition_2 μ K := (hd (Y × Y) Y Y).sub μ (U.prod U) K hP inf_le_left
  obtain ⟨h2, h2InProof_3⟩ := (hd (Y × Y) Y Y).parEqShift μ f (U.prod U) hP
  obtain ⟨h0, h0d⟩ := (hd (Y × Y) Y Y).parEqShift μ (LinearMap.snd Ω Y Y) K hK
  have hKs : K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, c⟩ ⟨⟨-, hk⟩, hs⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply] at hs hk
    subst hs
    simp only [hf, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, map_zero, add_zero] at hk
    simp [hk]
  have hbot : integralIdentity_2 μ (K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y)) = 0 := by
    rw [hKs]
    exact integralIdentityEqZero_9 (hd (Y × Y) (Y × Y) (Y × Y)) ((hd (Y × Y) Y Y).sub μ K ⊥ hK bot_le)
  have := finiteDimensionalInProof_29 hU
  have := finiteDimensionalInProof_29 hP
  have := finiteDimensionalInProof_29 hK
  have r1 : finrank Ω ((U.prod U).map f) + finrank Ω K = finrank Ω (U.prod U) :=
    finrankIdentity_71 f (U.prod U)
  have hIntegralIdentityIdentity_5 : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (μ b) f (U.prod U)) ((U.prod U).map f) =
      integralIdentity_2 μ (U.prod U) - integralIdentity_2 μ K := h2InProof_3
  have r2 := finrankIdentity_71 (LinearMap.snd Ω Y Y) K
  rw [hKs, finrank_bot] at r2
  have addBound : finrank Ω (U.prod U) = finrank Ω U + finrank Ω U := by
    rw [(Submodule.prodEquiv U U).finrank_eq, Module.finrank_prod]
  refine ⟨fun b => adjoinRootMaximalIdeal (μ b) (LinearMap.snd Ω Y Y) K, fun b => adjoinRootMaximalIdeal (μ b) f (U.prod U),
    K.map (LinearMap.snd Ω Y Y), (U.prod U).map f, h0, h2, by omega, by linarith, ?_, ?_⟩
  · intro b φ hφ h1
    obtain ⟨p, mulRingNorm, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).realInProof_16 (μ b) (LinearMap.snd Ω Y Y) K (hK.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨⟨hp1, hp2⟩, hpk⟩ := mulRingNorm
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    simp only [LinearMap.snd_apply] at hps
    subst hps
    have hu : u p.2 = (-1 : Ω) • p.1 := by
      have : p.1 + u p.2 = 0 := hpk
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨hp2, hn.2, hu ▸ U.smul_mem _ hp1, ?_⟩
    rw [hu, symEq (hU.1 b) _ hp1, Valuation.map_neg, Valuation.map_one, one_mul]
    exact hn.1
  · intro b φ hφ h1
    obtain ⟨p, mulRingNorm, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).realInProof_16 (μ b) f (U.prod U) (hP.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨hp1, hp2⟩ := mulRingNorm
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    exact ⟨p.1, hp1, p.2, hp2, hn.1, hn.2, hps.symm⟩

end Arithmetic.Parshin.LatticeChernInequality
