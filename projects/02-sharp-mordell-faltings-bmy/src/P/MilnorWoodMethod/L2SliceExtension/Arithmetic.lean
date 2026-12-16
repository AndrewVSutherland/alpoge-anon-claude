import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticInProof_238

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition IsOpenContDiffOnCondition)

theorem contDiffEqFderiv {n : ℕ} {K O : Set (Space n)} (hK : IsCompact K) (hO : IsOpen O) (eReal_11 : K ⊆ O) :
    ∃ ζ : Space n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, hLe_84⟩ := hK.exists_cthickening_subset_open hO eReal_11
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, rEqZero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Space n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (rEqZero x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans hLe_84, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem fderivIdentity_132 {n : ℕ} {g : Space n → ℂ} {y : Space n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : Space n) : endInProof_2 g y v = 0 ∧ fderivInProof_2 g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [Hyperbolic.endInProof_2, Hyperbolic.fderivInProof_2, hf]

theorem continuousGtHasCompactSupport (hF : CoordsSpaceFderivMemLpData) {n : ℕ} {g : Space n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgcImpl : HasCompactSupport g) (v : Space n) :
    Continuous (fun y => endInProof_2 g y v) ∧ HasCompactSupport (fun y => endInProof_2 g y v) ∧
      Continuous (fun y => fderivInProof_2 g y v) ∧ HasCompactSupport (fun y => fderivInProof_2 g y v) := by
  have hs : ∀ y, y ∉ tsupport g → endInProof_2 g y v = 0 ∧ fderivInProof_2 g y v = 0 := fun y hy =>
    fderivIdentity_132 ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    hgcImpl.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    hgcImpl.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem evalEqZero_7 {n : ℕ} {f g : Space n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgcImpl : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport hgcImpl (p := 2))

theorem memLpGtMul {n : ℕ} {f g : Space n → ℂ} (hg : Continuous g) (hgcImpl : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport hgcImpl volume).fun_mul hf

theorem rangeEqIdeal (evalEqPow : SchemeBranchSmoothCurveIntegralData) (hW : SpaceContDiffCondition_5) : SpaceIsOpenCondition_10 := by
  intro n O φ τ α b hO hφ hτ hα hb hFderivIdentity_3 hdivImpl
  obtain ⟨tendstoAtTop_25, hCardLeG, hnposInProof, inlInProof_57⟩ := hτ
  obtain ⟨ζ, hSumPiEquivProdPi, hXInProof, hPointwiseSubmoduleEqHmaps, hζ1⟩ := contDiffEqFderiv hCardLeG hO hnposInProof
  obtain ⟨ζ', hAlgOfSizeIdentity_19, hTsupport_3, hTsupport_4, hTsupport_2⟩ := contDiffEqFderiv hXInProof hO hPointwiseSubmoduleEqHmaps
  have hF := evalEqPow.first
  have hS := evalEqPow.second
  set hZeroGe_5 : Space n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with spaceInProof_51
  have hContDiffEqOfRealCLM : ContDiff ℝ ∞ hZeroGe_5 := Complex.ofRealCLM.contDiff.comp hSumPiEquivProdPi
  have hHasCompactSupportEqCompLeft : HasCompactSupport hZeroGe_5 := hXInProof.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, endInProof_2 hZeroGe_5 y v = 0 ∧ fderivInProof_2 hZeroGe_5 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => fderivIdentity_132 (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [spaceInProof_51, hz]) v⟩
  have hinImpl : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, endInProof_2 hZeroGe_5 y v = 0 ∧ fderivInProof_2 hZeroGe_5 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => fderivIdentity_132 (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [spaceInProof_51, hz]) v⟩
  set spaceInProof_42 : Space n → ℝ := fun y => ζ' y * φ y with spaceInProof_50
  have hφt : ContDiff ℝ ∞ spaceInProof_42 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact hAlgOfSizeIdentity_19.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : spaceInProof_42 =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hTsupport_4 h)).mono fun z hz => by
          simp [spaceInProof_50, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hTsupport : ∀ y ∈ tsupport ζ, spaceInProof_42 =ᶠ[𝓝 y] φ := fun y hy =>
    (hTsupport_2 y hy).mono fun z hz => by simp [spaceInProof_50, hz]
  set indicatorInProof_24 := O.indicator α with indicatorInProof_25
  set subInProof_39 := O.indicator b with indicatorInProof_26
  have hMemLpEqMemLpIndicatorIffRestrict : MemLp indicatorInProof_24 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp subInProof_39 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have hMemLpIdentity_3 : ∀ j, MemLp (fun y => indicatorInProof_24 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hMemLpEqMemLpIndicatorIffRestrict
  set c : Fin n → Space n → ℂ := fun j y => (Real.exp (-spaceInProof_42 y) : ℂ) * endInProof_2 hZeroGe_5 y (tendstoGtAtTop_3 j) with submoduleInProof_696
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := continuousGtHasCompactSupport hF hContDiffEqOfRealCLM hHasCompactSupportEqCompLeft (tendstoGtAtTop_3 j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set spaceInProof_48 : Space n → Space n := fun y => hZeroGe_5 y • indicatorInProof_24 y with spaceInProof_49
  set prodEvalIdentity : Space n → ℂ := fun y => hZeroGe_5 y * subInProof_39 y + ∑ j, c j y * indicatorInProof_24 y j with spaceInProof_46
  set γ : Fin n → Fin n → Space n → ℂ :=
    fun j k y => fderivInProof_2 hZeroGe_5 y (tendstoGtAtTop_3 j) * indicatorInProof_24 y k - fderivInProof_2 hZeroGe_5 y (tendstoGtAtTop_3 k) * indicatorInProof_24 y j with hKInProof_2
  have hαt : MemLp spaceInProof_48 2 := (hContDiffEqOfRealCLM.continuous.memLp_top_of_hasCompactSupport hHasCompactSupportEqCompLeft volume).smul hMemLpEqMemLpIndicatorIffRestrict
  have hMemLpIdentity_2 : ∀ j, MemLp (fun y => spaceInProof_48 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp prodEvalIdentity 2 := (memLpGtMul hContDiffEqOfRealCLM.continuous hHasCompactSupportEqCompLeft hbO).add
    (memLp_finsetSum _ fun j _ => memLpGtMul (hc j).1 (hc j).2 (hMemLpIdentity_3 j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := continuousGtHasCompactSupport hF hContDiffEqOfRealCLM hHasCompactSupportEqCompLeft (tendstoGtAtTop_3 j)
    obtain ⟨-, -, hk1Impl, hk2Impl⟩ := continuousGtHasCompactSupport hF hContDiffEqOfRealCLM hHasCompactSupportEqCompLeft (tendstoGtAtTop_3 k)
    exact (memLpGtMul hj1 hj2 (hMemLpIdentity_3 k)).sub (memLpGtMul hk1Impl hk2Impl (hMemLpIdentity_3 j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := hXInProof.isBounded.subset_closedBall 0
  have hTsupportIdentity : ∀ y : Space n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hTsupportEqTsupportCompSubset : tsupport hZeroGe_5 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have hUnivEqBy_7 : FderivCondition_2 univ spaceInProof_48 γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : Space n → ℂ := fun z => θ z * hZeroGe_5 z with coeffsInProof
    have hψ : ContDiffHasCompactSupportCondition O ψ :=
      (hS.parts n O θ hZeroGe_5 (tendstoGtAtTop_3 j) hO hθ.1.contDiffOn ⟨hContDiffEqOfRealCLM, hHasCompactSupportEqCompLeft, hTsupportEqTsupportCompSubset.trans hPointwiseSubmoduleEqHmaps⟩).1
    have hc0 := hFderivIdentity_3 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, fderivInProof_2 ψ y v = θ y * fderivInProof_2 hZeroGe_5 y v + fderivInProof_2 θ y v * hZeroGe_5 y := fun y v =>
      (hF.ring n θ hZeroGe_5 y v (hθ.1.differentiable (by simp) y)
        (hContDiffEqOfRealCLM.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * fderivInProof_2 ψ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 ψ y (tendstoGtAtTop_3 k)) y
        = γ j k y * θ y + (spaceInProof_48 y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_48 y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [hKInProof_2, spaceInProof_49, indicatorInProof_25, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [hKInProof_2, spaceInProof_49, indicatorInProof_25, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := evalEqZero_7 (hγ j k) hθ.1.continuous hθ.2.1
    have hi2Impl : Integrable (fun y => spaceInProof_48 y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_48 y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := continuousGtHasCompactSupport hF hθ.1 hθ.2.1 (tendstoGtAtTop_3 j)
      obtain ⟨-, -, hk1Impl, hk2Impl⟩ := continuousGtHasCompactSupport hF hθ.1 hθ.2.1 (tendstoGtAtTop_3 k)
      exact (evalEqZero_7 (hMemLpIdentity_2 k) hj1 hj2).sub (evalEqZero_7 (hMemLpIdentity_2 j) hk1Impl hk2Impl)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 hi2Impl] at hc0
    linear_combination hc0
  have blowupInProof : ArithmeticCondition_164 univ (fun y => Real.exp (-spaceInProof_42 y) • spaceInProof_48 y) prodEvalIdentity := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : Space n → ℂ := fun z => θ z * hZeroGe_5 z with coeffsInProof
    have hψ : ContDiffHasCompactSupportCondition O ψ :=
      (hS.parts n O θ hZeroGe_5 0 hO hθ.1.contDiffOn ⟨hContDiffEqOfRealCLM, hHasCompactSupportEqCompLeft, hTsupportEqTsupportCompSubset.trans hPointwiseSubmoduleEqHmaps⟩).1
    have hd0Impl := hdivImpl ψ hψ
    have hdψ : ∀ y v, endInProof_2 ψ y v = θ y * endInProof_2 hZeroGe_5 y v + endInProof_2 θ y v * hZeroGe_5 y := fun y v =>
      (hF.ring n θ hZeroGe_5 y v (hθ.1.differentiable (by simp) y)
        (hContDiffEqOfRealCLM.differentiable (by simp) y)).2.2.2.2.1
    set S : Space n → ℂ := fun y => ∑ j, indicatorInProof_24 y j * (c j y * θ y) with consInProof_35
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = subInProof_39 y * (hZeroGe_5 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, indicatorInProof_26, indicator_of_mem hy, coeffsInProof]
        ring
      · rw [indicator_of_notMem hy, indicatorInProof_26, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * endInProof_2 ψ y (tendstoGtAtTop_3 j)) y
        = (∑ j, (Real.exp (-spaceInProof_42 y) • spaceInProof_48 y) j * endInProof_2 θ y (tendstoGtAtTop_3 j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : spaceInProof_42 y = φ y := (hTsupport y hz).self_of_nhds
          simp only [consInProof_35, submoduleInProof_696, spaceInProof_49, indicatorInProof_25, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : hZeroGe_5 y = 0 := by simp [spaceInProof_51, h1]
          simp only [consInProof_35, submoduleInProof_696, spaceInProof_49, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [consInProof_35, spaceInProof_49, indicatorInProof_25, indicator_of_notMem hy]
    have hMulEqAdd_22 : ∀ y, prodEvalIdentity y * θ y = subInProof_39 y * (hZeroGe_5 y * θ y) + S y := by
      intro y
      simp only [spaceInProof_46, consInProof_35, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hEvalDistinctEqPull : Integrable (fun y => subInProof_39 y * (hZeroGe_5 y * θ y)) :=
      evalEqZero_7 hbO (hContDiffEqOfRealCLM.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have algebraMapIdeal : Integrable S := integrable_finsetSum _ fun j _ =>
      evalEqZero_7 (hMemLpIdentity_3 j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have hOneMulVecIdentity : Integrable (fun y => ∑ j, (Real.exp (-spaceInProof_42 y) • spaceInProof_48 y) j * endInProof_2 θ y (tendstoGtAtTop_3 j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := continuousGtHasCompactSupport hF hθ.1 hθ.2.1 (tendstoGtAtTop_3 j)
        have hg : Continuous (fun y => ((Real.exp (-spaceInProof_42 y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (evalEqZero_7 (g := fun y => ((Real.exp (-spaceInProof_42 y) : ℝ) : ℂ) * endInProof_2 θ y (tendstoGtAtTop_3 j)) (hMemLpIdentity_2 j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [hMulEqAdd_22]
    rw [integral_add hEvalDistinctEqPull algebraMapIdeal]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at hd0Impl
    simp only [hP, hQ] at hd0Impl
    rw [integral_add hOneMulVecIdentity algebraMapIdeal] at hd0Impl
    linear_combination hd0Impl
  have hbdImpl : ∀ y, R < ‖y‖ → spaceInProof_48 y = 0 ∧ prodEvalIdentity y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (hTsupportIdentity y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [spaceInProof_49, spaceInProof_51, h.1]
    · have h3 : hZeroGe_5 y = 0 := by simp [spaceInProof_51, h.1]
      simp only [spaceInProof_46, submoduleInProof_696,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [hKInProof_2, (h.2 _).2]
  have hvan : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := hinImpl y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [hKInProof_2, (h.2 _).2]
  have hW' := hW n spaceInProof_42 τ spaceInProof_48 prodEvalIdentity γ R hφt tendstoAtTop_25 inlInProof_57 hαt hbt hγ hbdImpl hvan hUnivEqBy_7 blowupInProof
  have heq : ∀ y, polynomialMvPolynomial_2 τ spaceInProof_42 y (spaceInProof_48 y) (prodEvalIdentity y) = polynomialMvPolynomial_2 τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := hinImpl y hy
      have hyO : y ∈ O := hnposInProof hy
      have ha : spaceInProof_48 y = α y := by simp [spaceInProof_49, spaceInProof_51, h1, indicatorInProof_25, indicator_of_mem hyO]
      have hb' : prodEvalIdentity y = b y := by
        have h3 : hZeroGe_5 y = 1 := by simp [spaceInProof_51, h1]
        simp only [spaceInProof_46, submoduleInProof_696, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, indicatorInProof_26, indicator_of_mem hyO]
      rw [ha, hb']
      have hPowNeMulNeZero : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.spaceInProof_5 n τ τ spaceInProof_42 φ y (α y) (b y)).1 EventuallyEq.rfl (hTsupport y hPowNeMulNeZero)
    · rw [(hS.spaceInProof_5 n τ τ spaceInProof_42 spaceInProof_42 y (spaceInProof_48 y) (prodEvalIdentity y)).2 hy,
        (hS.spaceInProof_5 n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, polynomialMvPolynomial_2 τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.spaceInProof_5 n τ τ φ φ y (α y) (b y)).2 fun h => hy (hnposInProof h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end arithmeticInProof_238


theorem arithmeticInProof_238 : ArithmeticCondition_443 := by
  exact Arithmetic.MilnorWood.L2Extension.arithmeticInProof_238.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
