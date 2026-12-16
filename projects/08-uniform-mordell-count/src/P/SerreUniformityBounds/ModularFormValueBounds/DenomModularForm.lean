module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition3
public import P.SerreUniformityBounds.ModularFormValueBounds.MDifferentiableDenom

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem zModIdentity_349 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    zMod_56 ρ S φ x = ∑ g ∈ S, zMod_13 ρ g φ x := by
  simp [zMod_56, Finset.sum_apply]

open ArithmeticVariantsCondition_33 in
theorem zMod_167 : ArithmeticVariantsCondition_96 := by
  intro symplecticGroupInProof_18 discriminantInProof_7 p n s k _ κ ρ S x hPBound_4 hT hS hW
  obtain ⟨integerInProof_20, hexpImpl⟩ := symplecticGroupInProof_18 p n s k κ ρ hPBound_4 hT hS hW
  choose f hf _ _ _ using discriminantInProof_7 p n s k κ ρ hPBound_4 hT hS hW
  choose a b hab _ using hexpImpl
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = expInProof_4 κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * zMod_56 ρ S (expInProof_4 κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have hMulIdentity_125 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * expInProof_4 κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have periodPair : dualInProof κ s (γ • τ) = fun y => zMod_13 ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => expInProof_4 κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := integerInProof_20 γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => expInProof_4 κ τ y * ModularForm.eta τ ^ s) = dualInProof κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : zMod_56 ρ S (expInProof_4 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * expInProof_4 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : zMod_56 ρ S (expInProof_4 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          zMod_56 ρ S (dualInProof κ s (γ • τ)) x := by
        rw [zModIdentity_349, zModIdentity_349, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (zModIdentity_46 ρ h _ _ x).symm
      rw [L, periodPair, zModIdentity_349]
      simp_rw [zModIdentity_46, zModIdentity_45]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [zMod_13, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := modularFormEqDenom γ τ
    have hw := expBoundEqIci hT
    have key : zMod_56 ρ S (expInProof_4 κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * expInProof_4 κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc zMod_56 ρ S (expInProof_4 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = zMod_56 ρ S (expInProof_4 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = zMod_56 ρ S (expInProof_4 κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (zMod_56 ρ S (expInProof_4 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * expInProof_4 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * expInProof_4 κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have zModCastHom_3 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [zModCastHom_3, _root_.zpow_neg, zpow_natCast]
    field_simp
  have continuousInProof_100 : ∀ τ, zMod_56 ρ S (expInProof_4 κ τ) x = ∑ z, c 1 z * expInProof_4 κ τ z := by
    intro τ
    rw [zModIdentity_349]
    simp only [hc, map_one, mul_one, zMod_13, Finset.sum_mul]
    exact Finset.sum_comm
  have hExpIdentity_75 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * expInProof_4 κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * expInProof_4 κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← periodicIdentity_9]
    ring
  have hfunImpl : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [hMulIdentity_125, hExpIdentity_75]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ subringInProof_6 p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have hMDifferentiableEqBy : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have hDifferentiableIdentity_2 : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, dualInProof]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), AnalyticAtCuspFunctionCondition p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [hfunImpl γ]
    have hq : AnalyticAtCuspFunctionCondition p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      outPrime_30 (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) hMDifferentiableEqBy fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, AnalyticAtCuspFunctionCondition p (B z) := fun z =>
      outPrime_30 (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (hDifferentiableIdentity_2 z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((sumMembership_52 _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have hmdImpl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← hfunImpl 1]
      funext τ
      rw [hMulIdentity_125, hg₀, continuousInProof_100]
    rw [e]
    exact mDifferentiable_2 hMDifferentiableEqBy (mDifferentiable (mDifferentiableMembership _ _ _ hDifferentiableIdentity_2) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := hmdImpl
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := hMulIdentity_125 γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, continuousInProof_100]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end Arithmetic.Variants.ModularFormHeights
