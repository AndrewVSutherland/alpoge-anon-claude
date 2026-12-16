import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.IsConstOfFderivWithinEqZeroFderivTheory

open scoped Topology
open Filter Module

noncomputable section

theorem existsLinearIndependent_3 {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (n : ℕ) (hn : n ≤ finrank ℂ (Submodule.span ℂ (Set.range v))) :
    ∃ e : Fin n → ι, LinearIndependent ℂ (v ∘ e) := by
  obtain ⟨κ, a, ha, hspImpl, hli⟩ := exists_linearIndependent' ℂ v
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : finrank ℂ (Submodule.span ℂ (Set.range (v ∘ a))) = Fintype.card κ :=
    finrank_span_eq_card hli
  rw [hspImpl] at hcard
  have hle : n ≤ Fintype.card κ := hcard ▸ hn
  let emb : Fin n ↪ κ := (Fin.castLEEmb hle).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ emb, hli.comp emb emb.injective⟩

theorem aevalNeZero_2 {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (hn : n ≤ A.rank) : ∃ (e₁ : Fin n → R) (e₂ : Fin n → D), (A.submatrix e₁ e₂).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at hn
  obtain ⟨e₂, he₂⟩ := existsLinearIndependent_3 A.col n hn
  let B : Matrix R (Fin n) ℂ := A.submatrix id e₂
  have hBc : LinearIndependent ℂ B.transpose.row := he₂
  have hBt : B.transpose.rank = n := by rw [hBc.rank_matrix, Fintype.card_fin]
  have hbasisInr : n ≤ finrank ℂ (Submodule.span ℂ (Set.range B.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose, hBt]
  obtain ⟨e₁, he₁⟩ := existsLinearIndependent_3 B.row n hbasisInr
  have hC : LinearIndependent ℂ (A.submatrix e₁ e₂).row := he₁
  have hu : IsUnit (A.submatrix e₁ e₂) := Matrix.linearIndependent_rows_iff_isUnit.mp hC
  exact ⟨e₁, e₂, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

theorem rLeRank {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (e₁ : Fin n → R) (e₂ : Fin n → D) (h : (A.submatrix e₁ e₂).det ≠ 0) : n ≤ A.rank := by
  have hu : IsUnit (A.submatrix e₁ e₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  exact h1 ▸ Matrix.rank_submatrix_le A e₁ e₂

theorem rankFinrank {D R : Type} [Fintype D] [Fintype R] [DecidableEq D]
    (h : (D → ℂ) → (R → ℂ)) (x : D → ℂ) :
    (UnlikelyIntersections.B.arithmeticEqMvPolynomial h x).rank = finrank ℂ (LinearMap.range
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) := by
  have e : (UnlikelyIntersections.B.arithmeticEqMvPolynomial h x).mulVecLin =
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)) := by
    apply LinearMap.ext; intro v
    simp only [UnlikelyIntersections.B.arithmeticEqMvPolynomial, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  rw [Matrix.rank, e]

theorem valueEqZero_1224 {V K F X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup X] [Module ℂ X]
    (G : V × K →ₗ[ℂ] F) (A : X →ₗ[ℂ] F) (B : V × K →ₗ[ℂ] X) (hG : G = A.comp B)
    (p : F →ₗ[ℂ] V) (hp : p.comp G = LinearMap.fst ℂ V K)
    (hA : finrank ℂ (LinearMap.range A) ≤ finrank ℂ V) (e : K) : G (0, e) = 0 := by
  by_contra hz
  let S : V × ℂ →ₗ[ℂ] F :=
    G.comp (LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton ℂ K e))
  have hS : ∀ u c, S (u, c) = G (u, c • e) := fun u c => rfl
  have resInProof_17 : ∀ x, p (G x) = x.1 := fun x => LinearMap.congr_fun hp x
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr ?_
    rintro ⟨u, c⟩ huc
    have hu0 : p (S (u, c)) = u := resInProof_17 (u, c • e)
    rw [huc, map_zero] at hu0
    subst hu0
    have hc : c • G (0, e) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero]; exact huc
    rcases smul_eq_zero.mp hc with hc | hc
    · simp [hc]
    · exact absurd hc hz
  have h1 : finrank ℂ (LinearMap.range S) = finrank ℂ V + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
  have h2 : LinearMap.range S ≤ LinearMap.range A := by
    refine (LinearMap.range_comp_le_range _ _).trans ?_
    rw [hG]; exact LinearMap.range_comp_le_range B A
  have h3 := Submodule.finrank_mono h2
  omega

theorem analyticAtIdentity_19 {D R : Type} [Fintype D] [Fintype R] (h : (D → ℂ) → (R → ℂ))
    (hcd : ContDiffAt ℂ 1 h 0)
    (hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ),
      finrank ℂ (LinearMap.range ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)))
        ≤ finrank ℂ (LinearMap.range
          ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))))
    (hlt : finrank ℂ (LinearMap.range
      ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) < Fintype.card D) :
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0 := by
  classical
  set L : (D → ℂ) →L[ℂ] (R → ℂ) := fderiv ℂ h 0 with hL
  set V : Submodule ℂ (R → ℂ) := LinearMap.range (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hV
  set K : Submodule ℂ (D → ℂ) := LinearMap.ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hK
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  obtain ⟨W', hKW⟩ := Submodule.exists_isCompl K
  let p : (R → ℂ) →L[ℂ] V :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto V W hVW)
  let q : (D → ℂ) →L[ℂ] K :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto K W' hKW)
  have hpV : ∀ v : V, p v = v := fun v => Submodule.projectionOnto_apply_left hVW v
  have hIrreducibleIdentity : ∀ v : K, q v = v := fun v => Submodule.projectionOnto_apply_left hKW v
  have hdiff : HasFDerivAt h L 0 := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  let φ : (D → ℂ) → V × K := fun x => (p (h x), q x)
  let T : (D → ℂ) →L[ℂ] V × K := (p.comp L).prod q
  have hInjectiveIdentity_2 : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have h1 : p (L x) = 0 := congrArg Prod.fst hx
    have h2 : q x = 0 := congrArg Prod.snd hx
    have hOneLeLog : L x = 0 := by
      have e1 := hpV ⟨L x, LinearMap.mem_range_self _ x⟩
      rw [show ((⟨L x, LinearMap.mem_range_self _ x⟩ : V) : R → ℂ) = L x from rfl, h1] at e1
      have e2 := congrArg Subtype.val e1
      simpa using e2.symm
    have hxK : x ∈ K := LinearMap.mem_ker.mpr hOneLeLog
    have e3Impl := hIrreducibleIdentity ⟨x, hxK⟩
    rw [show ((⟨x, hxK⟩ : K) : D → ℂ) = x from rfl, h2] at e3Impl
    have e4 := congrArg Subtype.val e3Impl
    simpa using e4.symm
  have hdim : finrank ℂ (D → ℂ) = finrank ℂ (V × K) := by
    rw [Module.finrank_prod]
    exact (LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))).symm
  have hSurjectiveIdentity_3 : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (T : (D → ℂ) →ₗ[ℂ] V × K))).mp hInjectiveIdentity_2
  let IntermediateFieldLeAntisymmIffClass : (D → ℂ) ≃L[ℂ] V × K :=
    (LinearEquiv.ofBijective (T : (D → ℂ) →ₗ[ℂ] V × K) ⟨hInjectiveIdentity_2, hSurjectiveIdentity_3⟩).toContinuousLinearEquiv
  have hTe : (IntermediateFieldLeAntisymmIffClass : (D → ℂ) →L[ℂ] V × K) = T := ContinuousLinearMap.ext fun x => rfl
  have hHasDerivAtEqDifferentiableAt : HasFDerivAt φ (IntermediateFieldLeAntisymmIffClass : (D → ℂ) →L[ℂ] V × K) 0 := by
    rw [hTe]; exact (p.hasFDerivAt.comp 0 hdiff).prodMk q.hasFDerivAt
  have hφc : ContDiffAt ℂ 1 φ 0 :=
    (p.contDiff.contDiffAt.comp 0 hcd).prodMk q.contDiff.contDiffAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  set ψ := hφc.localInverse hHasDerivAtEqDifferentiableAt hn with hDerivativeEqPow
  have finsuppSingle_55 : ContDiffAt ℂ 1 ψ (φ 0) := hφc.to_localInverse hHasDerivAtEqDifferentiableAt hn
  have finsuppSingle_54 : ψ (φ 0) = 0 := hφc.localInverse_apply_image hHasDerivAtEqDifferentiableAt hn
  have hri : ∀ᶠ y in 𝓝 (φ 0), φ (ψ y) = y :=
    (hφc.hasStrictFDerivAt' hHasDerivAtEqDifferentiableAt hn).eventually_right_inverse
  have hHasFDerivAt_2 : HasFDerivAt ψ (IntermediateFieldLeAntisymmIffClass.symm : V × K →L[ℂ] (D → ℂ)) (φ 0) :=
    (hφc.hasStrictFDerivAt' hHasDerivAtEqDifferentiableAt hn).to_localInverse.hasFDerivAt
  have hAddEqSubmodule : Tendsto ψ (𝓝 (φ 0)) (𝓝 0) := by
    have := finsuppSingle_55.continuousAt.tendsto
    rwa [finsuppSingle_54] at this
  have hNatDegreeEqPolynomial : ∀ᶠ x in 𝓝 (0 : D → ℂ), DifferentiableAt ℂ h x :=
    (hcd.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have hDifferentiableAtIdentity_25 : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y :=
    (finsuppSingle_55.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have hgood : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y ∧ DifferentiableAt ℂ h (ψ y) ∧
      finrank ℂ (LinearMap.range
        ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) ≤ finrank ℂ V ∧
      ∀ᶠ y' in 𝓝 y, φ (ψ y') = y' :=
    hDifferentiableAtIdentity_25.and ((hAddEqSubmodule.eventually hNatDegreeEqPolynomial).and ((hAddEqSubmodule.eventually hrank).and hri.eventually_nhds))
  have hzeroImpl : ∀ᶠ y in 𝓝 (φ 0), ∀ e : K,
      fderiv ℂ (fun y' => h (ψ y')) y ((0 : V), e) = 0 := by
    filter_upwards [hgood] with y hy e
    obtain ⟨hMatrixIdentity_18, hhy, hryImpl, hFderiv_7⟩ := hy
    have hg : HasFDerivAt (fun y' => h (ψ y')) ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y)) y :=
      hhy.hasFDerivAt.comp y hMatrixIdentity_18.hasFDerivAt
    have h1 : HasFDerivAt (fun y' => p (h (ψ y')))
        (p.comp ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y))) y :=
      p.hasFDerivAt.comp y hg
    have h2 : HasFDerivAt (fun y' => p (h (ψ y'))) (ContinuousLinearMap.fst ℂ V K) y :=
      hasFDerivAt_fst.congr_of_eventuallyEq (hFderiv_7.mono fun y' hy' => congrArg Prod.fst hy')
    have h12 := h1.unique h2
    rw [hg.fderiv]
    exact valueEqZero_1224
      (((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y) : V × K →L[ℂ] (R → ℂ)) : V × K →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ ψ y : V × K →L[ℂ] (D → ℂ)) : V × K →ₗ[ℂ] (D → ℂ)) rfl
      (p : (R → ℂ) →ₗ[ℂ] V) (LinearMap.ext fun x => DFunLike.congr_fun h12 x) hryImpl e
  obtain ⟨e, he⟩ : ∃ e : K, e ≠ 0 := by
    have hCoefficientNormEqMulPos : 0 < finrank ℂ K := by
      have h7 : finrank ℂ V + finrank ℂ K = finrank ℂ (D → ℂ) :=
        LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      rw [Module.finrank_fintype_fun_eq_card] at h7
      omega
    exact Module.finrank_pos_iff_exists_ne_zero.mp hCoefficientNormEqMulPos
  let ℓ : ℂ → V × K := fun w => φ 0 + w • ((0 : V), e)
  have hHasDerivAtIdentity : ∀ w, HasDerivAt ℓ ((0 : V), e) w := fun w => by
    have h8Impl := ((hasDerivAt_id w).smul_const ((0 : V), e)).const_add (φ 0)
    simp only [one_smul] at h8Impl
    exact h8Impl
  have hValueNonneg_25 : ℓ 0 = φ 0 := by simp [ℓ]
  have hTendstoIdentity_10 : Tendsto ℓ (𝓝 0) (𝓝 (φ 0)) := by
    have hc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
    have h9Impl := hc.tendsto 0
    rw [hValueNonneg_25] at h9Impl
    exact h9Impl
  refine ⟨fun w => ψ (ℓ w), ?_, ?_, ?_, ?_⟩
  · show ψ (ℓ 0) = 0
    rw [hValueNonneg_25, finsuppSingle_54]
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hTendstoIdentity_10.eventually hDifferentiableAtIdentity_25] with w hw
    exact hw.comp w (hHasDerivAtIdentity w).differentiableAt
  · have hByIdentity_580 : HasFDerivAt ψ (IntermediateFieldLeAntisymmIffClass.symm : V × K →L[ℂ] (D → ℂ)) (ℓ 0) := by
      rw [hValueNonneg_25]; exact hHasFDerivAt_2
    have hd : HasDerivAt (fun w => ψ (ℓ w)) (IntermediateFieldLeAntisymmIffClass.symm ((0 : V), e)) 0 :=
      hByIdentity_580.comp_hasDerivAt (0 : ℂ) (hHasDerivAtIdentity 0)
    rw [hd.deriv]
    intro h0
    apply he
    have h5 := congrArg IntermediateFieldLeAntisymmIffClass h0
    simp at h5
    exact h5
  · have hG : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (fun w => h (ψ (ℓ w))) 0 w := by
      filter_upwards [hTendstoIdentity_10.eventually (hgood.and hzeroImpl)] with w hw
      obtain ⟨⟨hMatrixIdentity_18, hhy, -, -⟩, hz⟩ := hw
      have hg : HasFDerivAt (fun y' => h (ψ y')) (fderiv ℂ (fun y' => h (ψ y')) (ℓ w)) (ℓ w) :=
        (hhy.comp (ℓ w) hMatrixIdentity_18).hasFDerivAt
      have h6Impl := hg.comp_hasDerivAt w (hHasDerivAtIdentity w)
      rw [hz e] at h6Impl
      exact h6Impl
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hG
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    have hconst : h (ψ (ℓ w)) = h (ψ (ℓ 0)) :=
      (convex_ball (0 : ℂ) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun w => h (ψ (ℓ w)))
        (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hball z hz).hasFDerivAt.fderiv]
          simp)
        hw (Metric.mem_ball_self hε)
    rw [hconst, hValueNonneg_25, finsuppSingle_54]

theorem hzeroRank : UnlikelyIntersections.B.ContDiffAtSubmatrixCondition := by
  intro D R _ _ _ h hcd hminImpl hrk
  classical
  have hzeroImpl : ∀ (e₁ : Fin ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).rank + 1) → R)
      (e₂ : Fin ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).rank + 1) → D),
      ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).submatrix e₁ e₂).det = 0 := by
    intro e₁ e₂
    by_contra hNeInProof
    have := rLeRank _ _ e₁ e₂ hNeInProof
    omega
  have logHeightLeFinrank : ∀ᶠ x in 𝓝 (0 : D → ℂ), ∀ (e₁ : Fin ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).rank + 1) → R)
      (e₂ : Fin ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).rank + 1) → D),
      ((UnlikelyIntersections.B.arithmeticEqMvPolynomial h x).submatrix e₁ e₂).det = 0 := by
    rw [eventually_all]; intro e₁
    rw [eventually_all]; intro e₂
    exact hminImpl _ e₁ e₂ (hzeroImpl e₁ e₂)
  have hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ), (UnlikelyIntersections.B.arithmeticEqMvPolynomial h x).rank ≤ (UnlikelyIntersections.B.arithmeticEqMvPolynomial h 0).rank := by
    filter_upwards [logHeightLeFinrank] with x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨e₁, e₂, hNeInProof⟩ := aevalNeZero_2 (UnlikelyIntersections.B.arithmeticEqMvPolynomial h x) _ (Nat.succ_le_of_lt hlt)
    exact hNeInProof (hx e₁ e₂)
  simp only [rankFinrank] at hrank hrk
  exact analyticAtIdentity_19 h hcd hrank hrk

end

end UnlikelyIntersections.B.IsConstOfFderivWithinEqZeroFderivTheory
