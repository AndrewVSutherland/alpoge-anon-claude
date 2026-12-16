import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNormHsDef
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleCoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.MulLtTrace
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma lEqZero_4 {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨hSubMemPow, hε2⟩, hPowEqMinLeRight⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg hPowEqMinLeRight hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨hSubMemPow, hε2⟩, hPowEqMinLeRight⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos hPowEqMinLeRight hε2
    linarith

private lemma matrixMulSmulEq_2 {g : ℕ} (τ₀ s : Pt g) (ε : ℝ) :
    complexOrderIsSymm τ₀ ((ε : ℂ) • s) = ε • complexOrderIsSymm τ₀ s := by
  ext i j
  simp [complexOrderIsSymm, xiImpl, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma toREqZero_3 {g : ℕ} (𝔥 : Lie g) (τ₁ : Pt g) (t : matrixSymplecticGroup g ℚ)
    (hN : SubSubmoduleCondition 𝔥 τ₁)
    (hminImpl : ∀ᶠ τ in nhdsWithin τ₁ (submoduleSubmodule 𝔥 τ₁), -(toR t * ofRealIdentity τ₁).trace ≤ -(toR t * ofRealIdentity τ).trace) :
    ∀ Y ∈ submoduleInProof_2 𝔥, Y ∈ normLeSingle τ₁ → SubringIsHomogeneousOneData Y → (toR t * ofRealIdentity τ₁ * Y).trace = 0 := by
  intro Y hElimEqBy hLamIdentity hNoncommRing
  have hs₁ : τ₁ ∈ pNeEval g := hN.1
  have h6Impl := sIdentityIsUnitIffNeZero g τ₁ hs₁
  have h7 := addIdentity_50 g τ₁ hs₁
  have h8Impl := coefficientNormHsDef g 𝔥 τ₁ hN
  have hcx : ContinuousOn (ofRealIdentity (g := g)) (pNeEval g) := (coefficientNormInProof_2 g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hLamIdentity hNoncommRing
  have sliceInProof_18 : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ hElimEqBy⟩
  obtain ⟨O, hO, hdisc⟩ := h6Impl.2.2.2.2.1
  have hInjectiveEqSubtype_7 : co τ₁ τ₁ = 0 := h6Impl.2.2.1
  have hByIdentity_653 : (0 : Pt g) ∈ metricStrictBound τ₁ := by
    have := (h6Impl.1 τ₁ hs₁).1
    rwa [hInjectiveEqSubtype_7] at this
  have hToR : grpOverComplexOrder τ₁ 0 = τ₁ := by
    have := (h6Impl.1 τ₁ hs₁).2
    rwa [hInjectiveEqSubtype_7] at this
  set p : ℝ → Pt g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have hByIdentity_190 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ metricStrictBound τ₁ := by
    have hSqrtEqMulNonneg_3 : (0 : Pt g) ∈ O := by
      rw [hdisc] at hByIdentity_653
      exact hByIdentity_653.1
    have logHeightLeFinrank : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds hSqrtEqMulNonneg_3)
    filter_upwards [logHeightLeFinrank] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have hptImpl : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (metricStrictBound τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, hByIdentity_190⟩
  have hγ : Filter.Tendsto (fun ε => grpOverComplexOrder τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((h6Impl.2.2.2.2.2.2 0 hByIdentity_653).tendsto).comp hptImpl
    rwa [hToR] at this
  have hSubmoduleSubmoduleEqBy : ∀ᶠ ε in nhds (0 : ℝ), grpOverComplexOrder τ₁ (p ε) ∈ submoduleSubmodule 𝔥 τ₁ := by
    filter_upwards [hByIdentity_190] with ε hε
    have hsg := (h6Impl.2.1 _ hε).1
    refine (h8Impl _ hsg).2 ?_
    rw [(h6Impl.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ sliceInProof_18
  have hByIdentity_843 : ∀ᶠ ε in nhds (0 : ℝ), grpOverComplexOrder τ₁ (p ε) ∈ pNeEval g := by
    filter_upwards [hByIdentity_190] with ε hε
    exact (h6Impl.2.1 _ hε).1
  have logHeightLeFinrank := (tendsto_nhdsWithin_iff.2 ⟨hγ, hSubmoduleSubmoduleEqBy⟩).eventually hminImpl
  have hJImpl : Filter.Tendsto (fun ε => ofRealIdentity (grpOverComplexOrder τ₁ (p ε))) (nhds 0) (nhds (ofRealIdentity τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hByIdentity_843⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * ofRealIdentity τ₁ - ofRealIdentity (grpOverComplexOrder τ₁ (p ε)) * Y)).trace with hGdef
  have hCoeffMemSubring : Continuous fun M : matrixSymplecticGroup g ℝ => (toR t * (Y * ofRealIdentity τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * ofRealIdentity τ₁ - ofRealIdentity τ₁ * Y)).trace)) :=
    (hCoeffMemSubring.tendsto _).comp hJImpl
  have hkeyImpl : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [hByIdentity_190, logHeightLeFinrank] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, matrixMulSmulEq_2, hsY] at hc
    set toRInProof_6 := ofRealIdentity (grpOverComplexOrder τ₁ ((ε : ℂ) • s)) with toRInProof_5
    have h' : toRInProof_6 + ε • (toRInProof_6 * Y) = ofRealIdentity τ₁ + ε • (Y * ofRealIdentity τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * toRInProof_6 = toR t * ofRealIdentity τ₁ + ε • (toR t * (Y * ofRealIdentity τ₁ - toRInProof_6 * Y)) := by
      have : toRInProof_6 = ofRealIdentity τ₁ + ε • (Y * ofRealIdentity τ₁ - toRInProof_6 * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have htrImpl : (toR t * toRInProof_6).trace = (toR t * ofRealIdentity τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * ofRealIdentity τ₁).trace ≤ -(toR t * toRInProof_6).trace := hm
    linarith
  have hL := lEqZero_4 hG hkeyImpl
  have hanti : ofRealIdentity τ₁ * Y + Y * ofRealIdentity τ₁ = 0 := by
    simpa [normLeSingle] using hLamIdentity
  have hAddEqZero_10 : Y * ofRealIdentity τ₁ = -(ofRealIdentity τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [hAddEqZero_10, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma traceIdentity_39 {g : ℕ} {J M : matrixSymplecticGroup g ℝ} (hJImpl : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, hJImpl, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma castInProof_87 {g : ℕ} {A : matrixSymplecticGroup g ℚ} (h : SubringIsHomogeneousOneData A) :
    SubringIsHomogeneousOneData (A.map (Rat.cast : ℚ → ℝ)) := by
  have hJImpl : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold SubringIsHomogeneousOneData
  rw [hJImpl, ← Matrix.transpose_map]
  exact this

private lemma submoduleBound_66 {g : ℕ} {𝔥 : Lie g} (h : MatrixMatrixCondition 𝔥) {Y : matrixSymplecticGroup g ℝ}
    (hY : Y ∈ submoduleInProof_2 𝔥) : SubringIsHomogeneousOneData Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact castInProof_87 (h A hA)
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma mulMemSubmodule_37 {g : ℕ} {𝔥 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔥 τ) {Y : matrixSymplecticGroup g ℝ}
    (hY : Y ∈ submoduleInProof_2 𝔥) : ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma addIff_24 {g : ℕ} {τ : Pt g} {Y : matrixSymplecticGroup g ℝ} :
    Y ∈ normLeSingle τ ↔ ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := by
  simp [normLeSingle, LinearMap.mem_ker]

private lemma toRIdentity_25 {g : ℕ} (𝔥 : Lie g) (τ₁ : Pt g) (t : matrixSymplecticGroup g ℚ)
    (hN : SubSubmoduleCondition 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ submoduleInProof_2 𝔥, Y ∈ normLeSingle τ₁ → SubringIsHomogeneousOneData Y → (toR t * ofRealIdentity τ₁ * Y).trace = 0) :
    ofRealIdentity τ₁ * toR t = toR t * ofRealIdentity τ₁ := by
  have hJJ : ofRealIdentity τ₁ * ofRealIdentity τ₁ = -1 := ((coefficientNormInProof_2 g).1 τ₁ hN.1).1
  have h1 : ofRealIdentity τ₁ * ofRealIdentity τ₁ + 1 = 0 := by rw [hJJ]; simp
  have h5 := submoduleInProof_102 g 𝔥 τ₁ hN
  have hT : toR t ∈ submoduleInProof_2 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ normLeSingle τ₁ ↔ ofRealIdentity τ₁ * Z + Z * ofRealIdentity τ₁ = 0 := fun Z => addIff_24
  set J := ofRealIdentity τ₁ with hJdef
  set T := toR t with hTdef
  set P := T + J * T * J with hPdef
  set K := T - J * T * J with hLogIdentity_4
  have hP : P ∈ submoduleInProof_2 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [hPdef]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have hMulNonneg_4 : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [hLogIdentity_4]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with hQEqAdd
  have hQ : Q ∈ submoduleInProof_2 𝔥 := mulMemSubmodule_37 hN hP
  have realInProof_73 : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [hQEqAdd]; noncomm_ring
    rw [h1] at e
    simpa using e
  have hAevalGtElim : Q = 0 := by
    refine h5.2.1 Q hQ fun Z hZImpl => ?_
    set MvPolynomialAevalCondition_8 := Z + J * Z * J with hZp
    set fractionRing_11 := Z - J * Z * J with hPowEqPowAdd
    have hSubmoduleEqAddMem : MvPolynomialAevalCondition_8 ∈ submoduleInProof_2 𝔥 := add_mem hZImpl (h5.1 Z hZImpl)
    have hAddIdentity_312 : J * MvPolynomialAevalCondition_8 + MvPolynomialAevalCondition_8 * J = 0 := by
      have e : J * MvPolynomialAevalCondition_8 + MvPolynomialAevalCondition_8 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [hZp]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hMulIdentity_482 : J * fractionRing_11 - fractionRing_11 * J = 0 := by
      have e : J * fractionRing_11 - fractionRing_11 * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [hPowEqPowAdd]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc MvPolynomialAevalCondition_8 hSubmoduleEqAddMem ((hanti MvPolynomialAevalCondition_8).2 hAddIdentity_312) (submoduleBound_66 hN.2.1 hSubmoduleEqAddMem)
    have hTraceIdentity_14 : (K * J * MvPolynomialAevalCondition_8).trace = 0 := by
      refine traceIdentity_39 hJJ (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * MvPolynomialAevalCondition_8) + K * J * MvPolynomialAevalCondition_8 * J = (J * K - K * J) * J * MvPolynomialAevalCondition_8 + K * J * (J * MvPolynomialAevalCondition_8 + MvPolynomialAevalCondition_8 * J) := by
        noncomm_ring
      rw [e, hMulNonneg_4, hAddIdentity_312]
      simp
    have realInProof_53 : (Q * fractionRing_11).trace = 0 := by
      refine traceIdentity_39 hJJ (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * fractionRing_11) + Q * fractionRing_11 * J = (J * Q + Q * J) * fractionRing_11 - Q * (J * fractionRing_11 - fractionRing_11 * J) := by
        noncomm_ring
      rw [e, realInProof_73, hMulIdentity_482]
      simp
    have hPtr : (P * J * MvPolynomialAevalCondition_8).trace = 0 := by
      have e : P * J * MvPolynomialAevalCondition_8 = (2 : ℝ) • (T * J * MvPolynomialAevalCondition_8) - K * J * MvPolynomialAevalCondition_8 := by
        rw [hPdef, hLogIdentity_4]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', hTraceIdentity_14]
      simp
    have hQp : (Q * MvPolynomialAevalCondition_8).trace = 0 := by
      have e : Q * MvPolynomialAevalCondition_8 = -((2 : ℝ) • (P * J * MvPolynomialAevalCondition_8)) := by
        rw [hQEqAdd, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, hPtr]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * MvPolynomialAevalCondition_8 + Q * fractionRing_11 := by
      rw [hZp, hPowEqPowAdd, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, realInProof_53] at this
    simpa using this
  have hP0 : P = 0 := by
    have hAddEqAbel : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [hQEqAdd, two_smul]; noncomm_ring
    rw [hAevalGtElim, h1, hAddEqAbel] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [hPdef]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma existsNhdsToR {g : ℕ} (J₀ : matrixSymplecticGroup g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ pNeEval g, ∀ t : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData t → (ofRealIdentity τ₁, toR t) ∈ V →
      ofRealIdentity τ₁ * toR t = toR t * ofRealIdentity τ₁ → FiniteDimensionalStarCondition τ₁ := by
  let _ : NormedRing (matrixSymplecticGroup g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (matrixSymplecticGroup g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ isIntegralInProof_181 => ?_⟩
  set J := ofRealIdentity τ₁ with hJdef
  set T := toR t with hTdef
  set B := toR A with hBdefImpl
  have hJJ : J * J = -1 := ((coefficientNormInProof_2 g).1 τ₁ hτ₁).1
  have hMulLeT_2 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, isIntegralInProof_181]
  set P := B + J * B * J with hPdef
  set E := J * (J - T) with hBallIdentity_2
  have hMulIdentity_335 : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [hMulLeT_2]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have hPdimT : P * T = T * P := by
    rw [hPdef, add_mul, mul_add, hMulLeT_2, hMulIdentity_335]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPdef]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [hJJ]; noncomm_ring
      _ = -(P * J) := by rw [hPdef]; noncomm_ring
  have hkeyImpl : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [hBallIdentity_2]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← hPdimT]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [hJJ, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [hkeyImpl, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have hSumMemRange : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 hSumMemRange
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPdef]; noncomm_ring
      _ = J * B - B * J := by rw [hJJ]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma isCompactMemSubmoduleSubmodule {g : ℕ} {𝔥 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔥 τ₀)
    (U : Set (Pt g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (Pt g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ submoduleSubmodule 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (submoduleSubmodule 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (Pt g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Pt g) := Matrix.normedSpace
  have _ : ProperSpace (Pt g) := FiniteDimensional.proper ℂ (Pt g)
  have hs₀ : τ₀ ∈ pNeEval g := hN.1
  obtain ⟨hcoImpl, hFrame_75, hInjectiveEqSubtype_7, -, ⟨O, hO, hdisc⟩, hIdealIdentity_4, hHdisc_4⟩ := sIdentityIsUnitIffNeZero g τ₀ hs₀
  have sliceInProof_18 : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ complexOrderIsSymm τ₀ s ∈ submoduleInProof_2 𝔥 :=
    ((addIdentity_50 g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ pNeEval g, τ ∈ submoduleSubmodule 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := coefficientNormHsDef g 𝔥 τ₀ hN
  have hByIdentity_653 : (0 : Pt g) ∈ metricStrictBound τ₀ := hInjectiveEqSubtype_7 ▸ (hcoImpl τ₀ hs₀).1
  have hToR : grpOverComplexOrder τ₀ 0 = τ₀ := by
    have := (hcoImpl τ₀ hs₀).2
    rwa [hInjectiveEqSubtype_7] at this
  have hByIdentity_674 : (0 : Pt g) ∈ O := by
    rw [hdisc] at hByIdentity_653
    exact hByIdentity_653.1
  obtain ⟨ε₁, hε₁, hMetricIsOpenIff_5⟩ := Metric.isOpen_iff.1 hO 0 hByIdentity_674
  have hpre : grpOverComplexOrder τ₀ ⁻¹' U ∈ nhdsWithin (0 : Pt g) (metricStrictBound τ₀) :=
    (hHdisc_4 0 hByIdentity_653).preimage_mem_nhdsWithin (hToR.symm ▸ hU)
  obtain ⟨ε₂, hε₂, hMetricMemNhdsWithinIff⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (Pt g) := (slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.closedBall 0 r with hS
  have hByIdentity_458 : S ⊆ metricStrictBound τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨hMetricIsOpenIff_5 ?_, ((sliceInProof_18 s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (Pt g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have hSphereMembership_2 : (slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have hIsCompactIdentity_3 : IsCompact ((slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨grpOverComplexOrder τ₀ '' S, grpOverComplexOrder τ₀ '' ((slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (hHdisc_4.mono hByIdentity_458),
    hIsCompactIdentity_3.image_of_continuousOn (hHdisc_4.mono (hSphereMembership_2.trans hByIdentity_458)), ?_, ?_,
    Set.image_mono hSphereMembership_2, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, hToR⟩
  · rintro ⟨s, hs, hseq⟩
    have hsdImpl := hByIdentity_458 (hSphereMembership_2 hs)
    have h1 : co τ₀ (grpOverComplexOrder τ₀ s) = s := (hFrame_75 s hsdImpl).2.1
    rw [hseq, hInjectiveEqSubtype_7] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have hsdImpl := hByIdentity_458 hs
    obtain ⟨dvdTrans_4, hcs, -⟩ := hFrame_75 s hsdImpl
    refine ⟨hMetricMemNhdsWithinIff ⟨?_, hsdImpl⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ dvdTrans_4, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have hsdImpl := hByIdentity_458 hs
    obtain ⟨dvdTrans_4, hcs, -⟩ := hFrame_75 s hsdImpl
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have algebraMapInProof_149 : ContinuousWithinAt (co τ₀) (pNeEval g) (grpOverComplexOrder τ₀ s) := hIdealIdentity_4 _ dvdTrans_4
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (grpOverComplexOrder τ₀ s) (pNeEval g) :=
      algebraMapInProof_149.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have hmemImpl : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (grpOverComplexOrder τ₀ s) (submoduleSubmodule 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem hmemImpl self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (hcoImpl τ' hw.1).2⟩

private lemma traceStrictBound {g : ℕ} (K : Set (Pt g)) (hK : IsCompact K)
    (hKs : K ⊆ pNeEval g) (J₀ : matrixSymplecticGroup g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * ofRealIdentity τ).trace - (J₀ * ofRealIdentity τ).trace| < ε := by
  have hC : IsCompact (ofRealIdentity '' K) :=
    hK.image_of_continuousOn ((coefficientNormInProof_2 g).2.2.1.mono hKs)
  have hP : ∀ M ∈ ofRealIdentity '' K, ∀ᶠ z : matrixSymplecticGroup g ℝ × matrixSymplecticGroup g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : matrixSymplecticGroup g ℝ × matrixSymplecticGroup g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (ofRealIdentity τ) ⟨τ, hτ, rfl⟩

theorem hselfUnfoldHcont : LieClosureCondition := by
  intro g 𝔥 τ₀ hA
  have h11Impl := (submoduleCoefficientNorm g τ₀).2.1 𝔥 hA
  have hN₀ : SubSubmoduleCondition 𝔥 τ₀ := h11Impl.1
  rw [h11Impl.2.1]
  have h9Impl := hselfUnfold g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ pNeEval g := hA.1
  have hcont : ContinuousOn (ofRealIdentity (g := g)) (pNeEval g) := (coefficientNormInProof_2 g).2.2.1
  have hsq : ∀ τ ∈ pNeEval g, ofRealIdentity τ * ofRealIdentity τ = -1 := fun τ hτ => ((coefficientNormInProof_2 g).1 τ hτ).1
  have hLevelEqSqrtNonneg : -(ofRealIdentity τ₀ * ofRealIdentity τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, hValueNonneg_31⟩ := existsNhdsToR (ofRealIdentity τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : ofRealIdentity ⁻¹' W₁ ∈ nhdsWithin τ₀ (pNeEval g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, hMemNhdsWithinIffExistsMemNhdsInter_2, hMemNhdsWithinIffExistsMemNhdsInter⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, hToR_6, hToR_11, hBK, hKU, hIsIntegralEqBy_14⟩ :=
    isCompactMemSubmoduleSubmodule hN₀ (U ∩ U₁) (Filter.inter_mem hU hMemNhdsWithinIffExistsMemNhdsInter_2)
  have hKs : K ⊆ pNeEval g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : matrixSymplecticGroup g ℝ, Continuous fun N : matrixSymplecticGroup g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, hAlgebraMapEqAeval_3⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(ofRealIdentity τ₀ * ofRealIdentity τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨signType_3, hInjectiveEqRingHom, hminImpl⟩ :=
        hB.exists_isMinOn h ((hf (ofRealIdentity τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have hNeInProof : signType_3 ≠ τ₀ := fun h => hToR_11 (h ▸ hInjectiveEqRingHom)
      have hlt := PrimeCharPCondition_10.mulLtTrace τ₀ signType_3 hs₀ (hKs (hBK hInjectiveEqRingHom)) hNeInProof
      refine ⟨-(ofRealIdentity τ₀ * ofRealIdentity signType_3).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 hminImpl τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := traceStrictBound K hK hKs (ofRealIdentity τ₀) (δ / 2) (by linarith)
  have hclImpl := ((analyticAtValuationSubring g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at hclImpl
  obtain ⟨t', ⟨hEImpl, hW₂'⟩, t, ht, rfl⟩ := hclImpl _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, hByIdentity_202, hminImpl⟩ :=
    hK.exists_isMinOn ⟨τ₀, hToR_6⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have hminImpl_2 : ∀ τ ∈ K, -(toR t * ofRealIdentity τ₁).trace ≤ -(toR t * ofRealIdentity τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 hminImpl τ hτ
  have hByIdentity_765 : τ₁ ∉ B := by
    intro hb
    have h1 := hminImpl_2 τ₀ hToR_6
    have h2 := abs_lt.1 (hEImpl τ₁ hByIdentity_202)
    have h3 := abs_lt.1 (hEImpl τ₀ hToR_6)
    have h4 := hAlgebraMapEqAeval_3 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hSubmoduleSubmoduleIdentity_2 : τ₁ ∈ submoduleSubmodule 𝔥 τ₀ := (hKU hByIdentity_202).2
  have hs₁ : τ₁ ∈ pNeEval g := hSubmoduleSubmoduleIdentity_2.1
  obtain ⟨hN₁, hToR_4, -⟩ := h9Impl.2.1 τ₁ hSubmoduleSubmoduleIdentity_2
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (submoduleSubmodule 𝔥 τ₁),
      -(toR t * ofRealIdentity τ₁).trace ≤ -(toR t * ofRealIdentity τ).trace := by
    rw [hToR_4]
    exact Filter.mem_of_superset (hIsIntegralEqBy_14 τ₁ ⟨hByIdentity_202, hByIdentity_765⟩) fun τ hτ => hminImpl_2 τ hτ
  have hcomm := toRIdentity_25 𝔥 τ₁ t hN₁ ht
    (toREqZero_3 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU hByIdentity_202).1.1, hSubmoduleSubmoduleIdentity_2,
    hValueNonneg_31 τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨hMemNhdsWithinIffExistsMemNhdsInter ⟨(hKU hByIdentity_202).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end SiegelModularVarieties
