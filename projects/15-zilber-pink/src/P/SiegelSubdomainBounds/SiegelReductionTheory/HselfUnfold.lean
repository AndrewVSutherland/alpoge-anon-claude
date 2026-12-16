import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNormHsDef
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem submoduleSpanInduction_4 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩) : SubringIsHomogeneousOneData Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have hJImpl : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [hJImpl, hT, hA] at hA'
    exact hA'
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem isClosedSubmodule (𝔩 : Lie g) : IsClosed (submoduleInProof_2 𝔩 : Set (matrixSymplecticGroup g ℝ)) :=
  Submodule.closed_of_finiteDimensional (submoduleInProof_2 𝔩)

private theorem hcontContinuousWithinAtMem (𝔩 : Lie g) (τ₀ : Pt g) {τ : Pt g} (hτ : τ ∈ pNeEval g)
    (hc : τ ∈ closure (submoduleSubmodule 𝔩 τ₀)) : τ ∈ submoduleSubmodule 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => ofRealIdentity τ - ofRealIdentity τ₀) (submoduleSubmodule 𝔩 τ₀) τ :=
    (((coefficientNormInProof_2 g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => ofRealIdentity τ - ofRealIdentity τ₀) '' submoduleSubmodule 𝔩 τ₀ ⊆ submoduleInProof_2 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (isClosedSubmodule 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem submoduleSubsetSpan_8 {𝔩 : Lie g} {τ₀ τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ₀) (hτ : τ ∈ submoduleSubmodule 𝔩 τ₀) :
    SubSubmoduleCondition 𝔩 τ := by
  obtain ⟨-, hspImpl, hn⟩ := h
  refine ⟨hτ.1, hspImpl, fun A hA => ?_⟩
  have hb := ((analyticAtValuationSubring g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : ofRealIdentity τ * toR A - toR A * ofRealIdentity τ = (ofRealIdentity τ₀ * toR A - toR A * ofRealIdentity τ₀) +
      ((ofRealIdentity τ - ofRealIdentity τ₀) * toR A - toR A * (ofRealIdentity τ - ofRealIdentity τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem addMemSubMemEq {𝔩 : Lie g} {τ₀ τ : Pt g} (hτ : τ ∈ submoduleSubmodule 𝔩 τ₀) :
    submoduleSubmodule 𝔩 τ = submoduleSubmodule 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem existsHdiscContinuous {τ₁ : Pt g} (h₁ : τ₁ ∈ pNeEval g) {s : Pt g} (hs : s.IsSymm)
    {U : Set (Pt g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ metricStrictBound τ₁ ∧ grpOverComplexOrder τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨mvPowerSeries_50, -, sumCondition_6, -, ⟨O, hO, hdisc⟩, -, hHuIdentity_2⟩ := sIdentityIsUnitIffNeZero g τ₁ h₁
  have h0 : (0 : Pt g) ∈ metricStrictBound τ₁ := by
    have := (mvPowerSeries_50 τ₁ h₁).1
    rwa [sumCondition_6] at this
  have hHsl_2 : grpOverComplexOrder τ₁ 0 = τ₁ := by
    have := (mvPowerSeries_50 τ₁ h₁).2
    rwa [sumCondition_6] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have hSqrtEqMulNonneg_3 : (0 : Pt g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have hMvPolynomialIdentity_12 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ metricStrictBound τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds hSqrtEqMulNonneg_3
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[metricStrictBound τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hMvPolynomialIdentity_12⟩
    simpa using hc.tendsto 0
  have hClosedBallIdentity : ∀ᶠ t : ℝ in 𝓝 0, grpOverComplexOrder τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (hHuIdentity_2 0 h0).tendsto.comp htend
    rw [hHsl_2] at hw
    exact hw (hU.mem_nhds hτ₁)
  have logHeightLeFinrank : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ metricStrictBound τ₁ ∧ grpOverComplexOrder τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((hMvPolynomialIdentity_12.and hClosedBallIdentity).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := logHeightLeFinrank.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem hantiHsSubset {𝔩 lieInProof_138 : Lie g} {τ₀ : Pt g} (h : SubSubmoduleCondition 𝔩 τ₀) (h' : SubSubmoduleCondition lieInProof_138 τ₀)
    (hle : submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀ ≤ submoduleInProof_2 lieInProof_138) : submoduleSubmodule 𝔩 τ₀ ⊆ submoduleSubmodule lieInProof_138 τ₀ := by
  intro τ hτ
  have hs := (coefficientNormHsDef g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((addIdentity_50 g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((addIdentity_50 g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice lieInProof_138 τ₀ :=
    (((addIdentity_50 g τ₀ h'.1).2.2.2 lieInProof_138 h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (coefficientNormHsDef g lieInProof_138 τ₀ h' τ hτ.1).2 hs'

private theorem matrixMulSmulEq_6 (τ₀ s : Pt g) (ε : ℝ) : complexOrderIsSymm τ₀ ((ε : ℂ) • s) = ε • complexOrderIsSymm τ₀ s := by
  ext i j
  simp [complexOrderIsSymm, xiImpl, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem existsNotLeIffExistsSubmodule {𝔩 lieInProof_138 : Lie g} {τ₁ : Pt g} (h : SubSubmoduleCondition 𝔩 τ₁) (h' : SubSubmoduleCondition lieInProof_138 τ₁)
    (hle : ¬ submoduleInProof_2 𝔩 ⊓ normLeSingle τ₁ ≤ submoduleInProof_2 lieInProof_138) {U : Set (Pt g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ submoduleSubmodule 𝔩 τ₁, τ ∉ submoduleSubmodule lieInProof_138 τ₁ := by
  obtain ⟨Y, hByIdentity_17, hSqrtBound_2⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨logInProof_161, hLamIdentity⟩ := Submodule.mem_inf.1 hByIdentity_17
  have h7 := addIdentity_50 g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hLamIdentity (submoduleSpanInduction_4 h.2.1 logInProof_161)
  obtain ⟨ε, hε, hd, hU'⟩ := existsHdiscContinuous h.1 hsym hU hτ₁
  obtain ⟨dvdTrans_4, hcoImpl, -⟩ := (sIdentityIsUnitIffNeZero g τ₁ h.1).2.1 _ hd
  have hslImpl : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ logInProof_161⟩
  refine ⟨grpOverComplexOrder τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun hinImpl => hSqrtBound_2 ?_⟩
  · refine (coefficientNormHsDef g 𝔩 τ₁ h _ dvdTrans_4).2 ?_
    rw [hcoImpl]
    exact (slice 𝔩 τ₁).smul_mem _ hslImpl
  · have hsl' := (coefficientNormHsDef g lieInProof_138 τ₁ h' _ dvdTrans_4).1 hinImpl
    rw [hcoImpl] at hsl'
    have hr := ((((addIdentity_50 g τ₁ h'.1).2.2.2 lieInProof_138 h').1 _).1 hsl').2
    rw [matrixMulSmulEq_6, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem finrankIdentity_77 (𝔩 : Lie g) : ∃ F : matrixSymplecticGroup g ℝ → ℝ, Continuous F ∧
    ∀ τ, SubSubmoduleCondition 𝔩 τ → F (ofRealIdentity τ) = finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (submoduleInProof_2 𝔩)
  set P : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := (submoduleInProof_2 𝔩).subtype ∘ₗ (submoduleInProof_2 𝔩).projectionOnto q hq with hP
  have hMvPolynomialIdentity_4 : ∀ Z, P Z ∈ submoduleInProof_2 𝔩 := fun Z => (((submoduleInProof_2 𝔩).projectionOnto q hq) Z).2
  have hAnalyticAtIdIdentity : ∀ Z ∈ submoduleInProof_2 𝔩, P Z = Z := fun Z hZImpl => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, hZImpl⟩]
  let T : matrixSymplecticGroup g ℝ → (matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (matrixSymplecticGroup g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : matrixSymplecticGroup g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : matrixSymplecticGroup g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have hJImpl : ofRealIdentity τ * ofRealIdentity τ = -1 := ((coefficientNormInProof_2 g).1 τ hN.1).1
    have h5 := (submoduleInProof_102 g 𝔩 τ hN).1
    have hproj : LinearMap.IsProj (submoduleInProof_2 𝔩 ⊓ normLeSingle τ) (T (ofRealIdentity τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(submoduleInProof_2 𝔩).smul_mem _ ((submoduleInProof_2 𝔩).add_mem (hMvPolynomialIdentity_4 Z) (h5 _ (hMvPolynomialIdentity_4 Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : ofRealIdentity τ * (ofRealIdentity τ * W * ofRealIdentity τ) = -(W * ofRealIdentity τ) := by
          rw [show ofRealIdentity τ * (ofRealIdentity τ * W * ofRealIdentity τ) = (ofRealIdentity τ * ofRealIdentity τ) * W * ofRealIdentity τ by noncomm_ring, hJImpl]
          noncomm_ring
        have e2 : ofRealIdentity τ * W * ofRealIdentity τ * ofRealIdentity τ = -(ofRealIdentity τ * W) := by
          rw [show ofRealIdentity τ * W * ofRealIdentity τ * ofRealIdentity τ = ofRealIdentity τ * W * (ofRealIdentity τ * ofRealIdentity τ) by noncomm_ring, hJImpl]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show ofRealIdentity τ * W + -(W * ofRealIdentity τ) + (W * ofRealIdentity τ + -(ofRealIdentity τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨hZ1, hZ2⟩
        rw [hT, hAnalyticAtIdIdentity Z hZ1]
        have hZImpl : ofRealIdentity τ * Z + Z * ofRealIdentity τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have e3Impl : ofRealIdentity τ * Z * ofRealIdentity τ = Z := by
          have : ofRealIdentity τ * Z = -(Z * ofRealIdentity τ) := eq_neg_of_add_eq_zero_left hZImpl
          rw [this, neg_mul, mul_assoc, hJImpl]
          simp
        rw [e3Impl, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← hproj.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem leRflZeroLeOneEq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have mulMemOfReal : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (mulMemOfReal n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (mulMemOfReal n c)

private theorem finrankIdentity_131 {𝔩 : Lie g} {τ₀ τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ₀) (hτ : τ ∈ submoduleSubmodule 𝔩 τ₀) :
    finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ) = finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀) := by
  obtain ⟨F, hF, linkInProof_3⟩ := finrankIdentity_77 𝔩
  obtain ⟨mvPowerSeries_50, mvPowerSeries_48, sumCondition_6, hHsl_6, -, -, hHsl_4⟩ := sIdentityIsUnitIffNeZero g τ₀ h.1
  have h8Impl := coefficientNormHsDef g 𝔩 τ₀ h
  have tendstoAtTop_25 : τ ∈ pNeEval g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (h8Impl τ tendstoAtTop_25).1 hτ
  have hsdImpl : s ∈ metricStrictBound τ₀ := (mvPowerSeries_50 τ tendstoAtTop_25).1
  have h0 : (0 : Pt g) ∈ metricStrictBound τ₀ := by
    rw [← sumCondition_6]
    exact (mvPowerSeries_50 τ₀ h.1).1
  have hTendstoEqProdMkNhds : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ metricStrictBound τ₀ := fun t ht =>
    hHsl_6.smul_mem_of_zero_mem h0 hsdImpl ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, grpOverComplexOrder τ₀ (t • s) ∈ submoduleSubmodule 𝔩 τ₀ := by
    intro t ht
    obtain ⟨dvdTrans_4, hcoImpl, -⟩ := mvPowerSeries_48 _ (hTendstoEqProdMkNhds t ht)
    refine (h8Impl _ dvdTrans_4).2 ?_
    rw [hcoImpl]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (ofRealIdentity (grpOverComplexOrder τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((coefficientNormInProof_2 g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact hHsl_4.comp (continuous_id.smul continuous_const).continuousOn fun t ht => hTendstoEqProdMkNhds t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (ofRealIdentity (grpOverComplexOrder τ₀ (t • s))) = n := fun t ht =>
    ⟨_, linkInProof_3 _ (submoduleSubsetSpan_8 h (hws t ht))⟩
  have key := leRflZeroLeOneEq hf hn
  have e0 : grpOverComplexOrder τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← sumCondition_6]
    exact (mvPowerSeries_50 τ₀ h.1).2
  have e1 : grpOverComplexOrder τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (mvPowerSeries_50 τ tendstoAtTop_25).2
  simp only [e0, e1] at key
  rw [linkInProof_3 τ₀ h, linkInProof_3 τ (submoduleSubsetSpan_8 h hτ)] at key
  exact_mod_cast key.symm

private theorem existsInductionOnEmpty_4 {𝔩 : Lie g} {τ₀ : Pt g} (h : SubSubmoduleCondition 𝔩 τ₀)
    (𝒳 : Finset (Set (Pt g))) (hSubmoduleSubmoduleIdentity : ∀ X ∈ 𝒳, (∃ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' ∧ X = submoduleSubmodule lieInProof_138 τ') ∧ ¬ submoduleSubmodule 𝔩 τ₀ ⊆ X)
    {U : Set (Pt g)} (hU : IsOpen U) (hNeInProof : (U ∩ submoduleSubmodule 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ submoduleSubmodule 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (Pt g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := hNeInProof
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨lieInProof_138, τ', hN', rfl⟩, hns⟩ := hSubmoduleSubmoduleIdentity _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, hHsl_5, hHsl_3⟩ := hNeInProof
    have hfind : ∃ τ₂ ∈ U ∩ submoduleSubmodule 𝔩 τ₀, τ₂ ∉ submoduleSubmodule lieInProof_138 τ' := by
      by_cases hinImpl : τ₁ ∈ submoduleSubmodule lieInProof_138 τ'
      · have hN1 := submoduleSubsetSpan_8 h hHsl_3
        have hLogEqDivLeSelf := submoduleSubsetSpan_8 hN' hinImpl
        have e1 := addMemSubMemEq hHsl_3
        have e2 := addMemSubMemEq hinImpl
        have hle : ¬ submoduleInProof_2 𝔩 ⊓ normLeSingle τ₁ ≤ submoduleInProof_2 lieInProof_138 := fun hle => hns (by
          rw [← e1, ← e2]
          exact hantiHsSubset hN1 hLogEqDivLeSelf hle)
        obtain ⟨τ₂, ⟨hU2Impl, hW2Impl⟩, hn2⟩ := existsNotLeIffExistsSubmodule hN1 hLogEqDivLeSelf hle hU hHsl_5
        rw [e1] at hW2Impl
        rw [e2] at hn2
        exact ⟨τ₂, ⟨hU2Impl, hW2Impl⟩, hn2⟩
      · exact ⟨τ₁, ⟨hHsl_5, hHsl_3⟩, hinImpl⟩
    obtain ⟨τ₂, ⟨hU2Impl, hW2Impl⟩, hn2⟩ := hfind
    have hclImpl : τ₂ ∉ closure (submoduleSubmodule lieInProof_138 τ') := fun hc => hn2 (hcontContinuousWithinAtMem lieInProof_138 τ' hW2Impl.1 hc)
    obtain ⟨τ, ⟨integerInProof_30, hLe_10⟩, hPowNeLeftNeZeroOfMul⟩ := ih (fun Y hY => hSubmoduleSubmoduleIdentity Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨hU2Impl, hclImpl⟩, hW2Impl⟩
    refine ⟨τ, ⟨integerInProof_30.1, hLe_10⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact integerInProof_30.2 (subset_closure h1)
    · exact hPowNeLeftNeZeroOfMul h1

theorem hselfUnfold : LieSubmoduleSubmoduleCondition := by
  intro g 𝔩 τ₀ h
  have hself : τ₀ ∈ submoduleSubmodule 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨hself, fun τ hτ => ⟨submoduleSubsetSpan_8 h hτ, addMemSubMemEq hτ, ?_⟩,
    fun τ hτ hc => hcontContinuousWithinAtMem 𝔩 τ₀ hτ hc, fun lieInProof_138 h' => ?_, ?_⟩
  · unfold minpolyIdentity
    rw [finrankIdentity_131 h hτ]
  · have key : submoduleSubmodule 𝔩 τ₀ ⊆ submoduleSubmodule lieInProof_138 τ₀ ↔ submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀ ≤ submoduleInProof_2 lieInProof_138 := by
      refine ⟨fun hsub => ?_, hantiHsSubset h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := existsNotLeIffExistsSubmodule h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀ ≤ submoduleInProof_2 lieInProof_138 ⊓ normLeSingle τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (addIdentity_50 g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (addIdentity_50 g τ₀ h.1).2.2.2 lieInProof_138 h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun hmdImpl => Subset.antisymm hsub (hantiHsSubset h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO isSymmInProof_32 hfin hform hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, hPowNeLeftNeZeroOfMul⟩ := existsInductionOnEmpty_4 h F
      (fun X hX => ⟨hform X hX, hno X hX⟩) hO ⟨τ₀, isSymmInProof_32, hself⟩
    exact hPowNeLeftNeZeroOfMul (hcov hτ)

end SiegelModularVarieties
