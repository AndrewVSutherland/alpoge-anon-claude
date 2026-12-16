import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

namespace ThetaFunctions

open Filter Topology Module

private def toFunToSubmodule (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun := toSubmoduleInProof
  map_add' a b := by ext i; simp [toSubmoduleInProof]
  map_smul' c a := by ext i; simp [toSubmoduleInProof]

private theorem injectiveInProof_239 (ι : Type) : Function.Injective (toFunToSubmodule ι) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [toFunToSubmodule, toSubmoduleInProof] using this

private theorem oneLeToSubmodule {ι : Type} [Fintype ι] (a : ι → ℤ) (ha : a ≠ 0) : 1 ≤ ‖toSubmoduleInProof a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have h1 : (1 : ℝ) ≤ |(a i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  calc (1 : ℝ) ≤ ‖toSubmoduleInProof a i‖ := by simpa [toSubmoduleInProof, Real.norm_eq_abs] using h1
    _ ≤ ‖toSubmoduleInProof a‖ := norm_le_pi_norm (toSubmoduleInProof a) i

private theorem topIdentity_86 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (Set.range (toSubmoduleInProof : (ι → ℤ) → ι → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  by_cases h : j = i
  · subst h; simp [toSubmoduleInProof]
  · simp [toSubmoduleInProof, h]

private theorem tendstoMembership {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [ProperSpace C] (Γ : AddSubgroup C) (h : ∀ r : ℝ, 0 < r → ∃ x ∈ Γ, x ≠ 0 ∧ ‖x‖ < r) :
    ∃ w : C, ‖w‖ = 1 ∧ ∀ t : ℝ, ∃ x : ℕ → C, (∀ k, x k ∈ Γ) ∧ Tendsto x atTop (𝓝 (t • w)) := by
  choose γ hprimeInProof_2 hValueNonneg_24 minConditionMatrix using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnorm : Tendsto (fun k => ‖γ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => (minConditionMatrix k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ k, 0 < ‖γ k‖ := fun k => norm_pos_iff.mpr (hValueNonneg_24 k)
  have hu : ∀ k, ‖γ k‖⁻¹ • γ k ∈ Metric.sphere (0 : C) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : C) 1).tendsto_subseq hu
  refine ⟨w, by simpa using hw, fun t => ?_⟩
  refine ⟨fun k => ⌊t / ‖γ (φ k)‖⌋ • γ (φ k), fun k => Γ.zsmul_mem (hprimeInProof_2 _) _, ?_⟩
  have hr : Tendsto (fun k => ‖γ (φ k)‖) atTop (𝓝 0) := hnorm.comp hφ.tendsto_atTop
  have hfl : Tendsto (fun k => (⌊t / ‖γ (φ k)‖⌋ : ℝ) * ‖γ (φ k)‖) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hr
    have hp := hpos (φ k)
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (t / ‖γ (φ k)‖))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / ‖γ (φ k)‖))
    rw [add_mul, one_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (hfl.smul hlim).congr (fun k => ?_)
  rw [Function.comp_apply]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one, Int.cast_smul_eq_zsmul]

theorem hwHf : BallSigCondition := by
  intro ι _ _ U L N hN hL
  classical
  obtain ⟨C, boundInProof_9⟩ := Submodule.exists_isCompl U
  set π : (ι → ℝ) →ₗ[ℝ] C := Submodule.projectionOnto C U boundInProof_9.symm with hπ
  set g : (ι → ℤ) →ₗ[ℤ] C := (π.restrictScalars ℤ).comp (toFunToSubmodule ι) with hgdef
  have hg : ∀ a, g a = π (toSubmoduleInProof a) := fun a => rfl
  have hkerImpl : ∀ a, g a = 0 ↔ toSubmoduleInProof a ∈ U := fun a => by
    rw [hg, hπ, Submodule.projectionOnto_apply_eq_zero_iff]
  have key : ∀ a, ((g a : C) : ι → ℝ) = -(Submodule.projectionOnto U C boundInProof_9 (toSubmoduleInProof a) : ι → ℝ) + toSubmoduleInProof a := by
    intro a
    rw [hg, eq_neg_add_iff_add_eq]
    have h := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id boundInProof_9) (toSubmoduleInProof a)
    simpa [hπ] using h
  by_cases hd : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ LinearMap.range g, x ≠ 0 → r ≤ ‖x‖
  · left
    obtain ⟨r, hr, hProjectionOnto⟩ := hd
    have hspanImpl : Submodule.span ℝ ((LinearMap.range g : Submodule ℤ C) : Set C) = ⊤ := by
      have hsetImpl : ((LinearMap.range g : Submodule ℤ C) : Set C) = π '' Set.range toSubmoduleInProof := by
        ext x
        simp only [LinearMap.coe_range, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨toSubmoduleInProof a, ⟨a, rfl⟩, (hg a).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, hg a⟩
      rw [hsetImpl, ← Submodule.map_span, topIdentity_86, Submodule.map_top, hπ,
        Submodule.range_projectionOnto]
    have : DiscreteTopology (LinearMap.range g) :=
      DiscreteTopology.of_forall_le_norm hr fun x hx =>
        hProjectionOnto x x.2 (by simpa using hx)
    have : IsZLattice ℝ (LinearMap.range g) := ⟨hspanImpl⟩
    have hrank : finrank ℤ (LinearMap.range g) = finrank ℝ C := ZLattice.rank ℝ _
    have mvPolynomialInProof_1019 : finrank ℤ (LinearMap.range g) + finrank ℤ (LinearMap.ker g) = Fintype.card ι := by
      rw [← g.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
        Module.finrank_fintype_fun_eq_card]
    have hdim : finrank ℝ U + finrank ℝ C = Fintype.card ι := by
      rw [Submodule.finrank_add_eq_of_isCompl boundInProof_9, Module.finrank_fintype_fun_eq_card]
    have hMulNonneg : finrank ℤ (LinearMap.ker g) = finrank ℝ U := by omega
    set s : Set (ι → ℝ) := {x | x ∈ U ∧ ∃ a, x = toSubmoduleInProof a} with hs
    have hByIdentity_371 : s = toFunToSubmodule ι '' (LinearMap.ker g : Set (ι → ℤ)) := by
      ext x
      simp only [hs, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, hkerImpl]
      constructor
      · rintro ⟨hx, a, rfl⟩; exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    have hSubmoduleEqLinearMap : Submodule.span ℤ s = (LinearMap.ker g).map (toFunToSubmodule ι) := by
      rw [hByIdentity_371, ← Submodule.map_span, Submodule.span_eq]
    have hdisc : DiscreteTopology (Submodule.span ℤ s) := by
      refine DiscreteTopology.of_forall_le_norm one_pos fun x hx => ?_
      have hx' : (x : ι → ℝ) ∈ (LinearMap.ker g).map (toFunToSubmodule ι) := hSubmoduleEqLinearMap ▸ x.2
      obtain ⟨a, -, ha⟩ := hx'
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hx
        ext1
        simpa using ha.symm
      calc (1 : ℝ) ≤ ‖toSubmoduleInProof a‖ := oneLeToSubmodule a ha0
        _ = ‖x‖ := by rw [show toSubmoduleInProof a = (x : ι → ℝ) from ha]; rfl
    have hRealEqTrue := Real.finrank_eq_int_finrank_of_discrete hdisc
    have hint : Set.finrank ℤ s = finrank ℝ U := by
      rw [Set.finrank, hSubmoduleEqLinearMap, ← hMulNonneg]
      exact ((LinearMap.ker g).equivMapOfInjective _ (injectiveInProof_239 ι)).finrank_eq.symm
    have hle : Submodule.span ℝ s ≤ U := Submodule.span_le.mpr fun x hx => hx.1
    have heq : Submodule.span ℝ s = U :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [← Set.finrank, hRealEqTrue, hint])
    exact heq.ge
  · right
    push Not at hd
    have : ProperSpace C := FiniteDimensional.proper_real C
    obtain ⟨w, hw1, hw⟩ := tendstoMembership (LinearMap.range g).toAddSubgroup hd
    refine ⟨(w : ι → ℝ), ?_, fun t => ?_⟩
    · intro hwUImpl
      have hmem : (w : ι → ℝ) ∈ U ⊓ C := ⟨hwUImpl, w.2⟩
      rw [boundInProof_9.inf_eq_bot, Submodule.mem_bot] at hmem
      have : w = 0 := Subtype.ext hmem
      simp [this] at hw1
    · obtain ⟨x, hProjectionOnto_2, hx⟩ := hw (t / N)
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hlim : Tendsto (fun k => ((N • x k : C) : ι → ℝ)) atTop (𝓝 (t • (w : ι → ℝ))) := by
        have h1 := (continuous_subtype_val.tendsto _).comp (hx.const_smul (N : ℝ))
        convert h1 using 1
        · funext k
          simp [Nat.cast_smul_eq_nsmul]
        · simp [smul_smul, mul_div_cancel₀ t hN']
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      obtain ⟨a, ha⟩ := hProjectionOnto_2 k
      refine ⟨_, neg_mem (Submodule.projectionOnto U C boundInProof_9 (toSubmoduleInProof (N • a))).2, N • a, hL a, ?_⟩
      rw [← key, ← ha, map_nsmul]

end ThetaFunctions
