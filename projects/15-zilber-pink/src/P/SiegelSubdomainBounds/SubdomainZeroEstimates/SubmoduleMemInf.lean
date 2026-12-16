import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNormHsDef
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix

private lemma differentiableAtGtProd_2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiableAtGtDet_2 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (differentiableAtGtProd_2 _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma differentiableAtGtAdjugate {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiableAtGtDet_2 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma differentiableAtGt_8 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (hdetImpl : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiableAtGtDet_2 F x hF).inv hdetImpl).mul (differentiableAtGtAdjugate F x hF i j)

theorem submoduleMemInf : BallEncardCondition := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ pNeEval g := hN.1
  obtain ⟨hcoImpl, hFrame_75, hFrame_79, hconv, ⟨O, hO, hdisc⟩, hIdealIdentity_4, -⟩ := sIdentityIsUnitIffNeZero g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := addIdentity_50 g τ₀ h₀
  obtain ⟨hslImpl, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (minpolyIdentity 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (minpolyIdentity 𝔩 τ₀) → ℂ) →ₗ[ℂ] Pt g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (minpolyIdentity 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have hEImpl : ∀ w, E' w = E w := fun w => rfl
  have hEmem : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have hInjectiveEqSubtype_2 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have hContinuousIdentity_29 : Continuous E := E'.continuous
  have hIsSymmEqHEmem : ∀ w, (E w).IsSymm := fun w => ((hslImpl _).1 (hEmem w)).1
  have detFinThree_13 : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' metricStrictBound τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, hIsSymmEqHEmem w]
  have hIsOpenEqIsOpenBall : IsOpen (E ⁻¹' metricStrictBound τ₀) := hD ▸ hContinuousIdentity_29.isOpen_preimage _ hO
  have hD0 : (0 : Fin (minpolyIdentity 𝔩 τ₀) → ℂ) ∈ E ⁻¹' metricStrictBound τ₀ := by
    show E 0 ∈ metricStrictBound τ₀
    rw [map_zero, ← hFrame_79]
    exact (hcoImpl τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' metricStrictBound τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => grpOverComplexOrder τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [grpOverComplexOrder, Matrix.add_apply]
    exact (differentiableAt_const _).add (differentiableAtGt_8
      (fun w => (τ₀ - grpOver τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (detFinThree_13 w a c))
      (hFrame_75 (E w) hw).2.2 i j)
  have hDetDistinct_5 : (τ₀ - grpOver τ₀).det ≠ 0 := by
    intro h
    have := (hFrame_75 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' metricStrictBound τ₀, fun w => grpOverComplexOrder τ₀ (E w),
    ⟨hIsOpenEqIsOpenBall, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show grpOverComplexOrder τ₀ (E 0) = τ₀
    rw [map_zero, ← hFrame_79]
    exact (hcoImpl τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := hFrame_75 (E w) hw
      exact (coefficientNormHsDef g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact hEmem w)
    · intro hτ
      have tendstoAtTop_25 : τ ∈ pNeEval g := hτ.1
      have hDivMulCancelIdentity := (coefficientNormHsDef g 𝔩 τ₀ hN τ tendstoAtTop_25).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, hDivMulCancelIdentity⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, hDivMulCancelIdentity⟩, ?_, ?_⟩
      · show E _ ∈ metricStrictBound τ₀
        rw [hE]
        exact (hcoImpl τ tendstoAtTop_25).1
      · show grpOverComplexOrder τ₀ (E _) = τ
        rw [hE]
        exact (hcoImpl τ tendstoAtTop_25).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hInjectiveEqSubtype_2)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn hIdealIdentity_4,
      fun w hw => ?_⟩
    show F (co τ₀ (grpOverComplexOrder τ₀ (E w))) = w
    rw [(hFrame_75 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - grpOver τ₀)⁻¹ - (τ₀ - grpOver τ₀)⁻¹) i j
    have mvPowerSeriesConstantCoeff_4 : (fun (i j : Fin g) => grpOverComplexOrder τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← hFrame_79, (hcoImpl τ₀ h₀).2]
    have differentiableOnInProof_13 : DifferentiableAt ℂ ψ (fun (i j : Fin g) => grpOverComplexOrder τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine differentiableAtGt_8 (fun X => Matrix.of X - grpOver τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [mvPowerSeriesConstantCoeff_4]
        exact hDetDistinct_5
    have hcomp : ψ ∘ (fun w (i j : Fin g) => grpOverComplexOrder τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [hIsOpenEqIsOpenBall.mem_nhds hD0] with w hw
      show (co τ₀ (grpOverComplexOrder τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(hFrame_75 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => grpOverComplexOrder τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => grpOverComplexOrder τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 differentiableOnInProof_13 (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => grpOverComplexOrder τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact hInjectiveEqSubtype_2 this

end SiegelModularVarieties
