import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.Hscalar
import P.SiegelModularVarieties.EtaleCoordinates.SubtypeAnalyticAtId
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem MvPolynomialEvalCondition_14.zModEqComap {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : MvPolynomialEvalCondition_14 D a) {φ : d' → d}
    (hφ : Function.Injective φ) : MvPolynomialEvalCondition_14 D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem PolynomialMvPolynomialCondition_2.mvPolynomialRename_3 {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : PolynomialMvPolynomialCondition_2 D (fun w k => a w (φ k)) f) : PolynomialMvPolynomialCondition_2 D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold subInProof_4 at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem maxIdentityMulPos : InlInrSubringCondition := by
  intro maxIdentity j2Impl exactsSubmoduleIdentity coreInProof_54 coreInProof_64 prodEqMul maxLeMaxRightMap lieInProof_5 symInProof_14 symInProof_13 g M 𝒯 hL c₀ v1 hvImpl h0
  obtain ⟨L₁, W, hL1Impl, hW, hdetImpl, hPowEqMatrix⟩ := coreInProof_54 g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 hvImpl h0
  obtain ⟨M₀, hM0Impl, hlev⟩ := maxIdentity g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos hM0Impl hL1Impl
  obtain ⟨finiteSet, hL'⟩ := hlev (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : toLexInProof g M → toLexInProof g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have hupImpl : ∀ τ c, spanBound (M * (M₀ * L₁)) τ (up c) = spanBound M τ c := fun τ c => by
    unfold spanBound
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.aevalIdentity_3 _ hvImpl
  obtain ⟨U, hU⟩ := prodEqMul g _ finiteSet hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := maxLeMaxRightMap g M 𝒯 hL c₀ v1 hvImpl h0
  obtain ⟨𝓜, hM, hmodImpl, hinv⟩ := lieInProof_5 g _ finiteSet hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := coreInProof_64 g _ finiteSet hL'
  obtain ⟨hΓ, mvPowerSeriesPderiv, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = matrixIdentity_3 M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [elimSpanBound, Option.elim, matrixIdentity_3, hupImpl]
  have hmem : ∀ v ∈ U.Ω, v ∈ submoduleInProof_11 g ∧ spanBound M (sym v) c₀ ≠ 0 := fun v h => by
    rw [mvPowerSeriesPderiv] at h
    exact ⟨h.1, hupImpl _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [mvPowerSeriesPderiv]
    exact ⟨hvImpl, by rw [hupImpl]; exact h0, hχ⟩
  simp only [hupImpl] at hinv
  obtain ⟨X, G, hF⟩ := symInProof_14 g _ U _ 𝓜 hM v1 hv1 (fun v => (spanBound M (sym v) c₀)⁻¹ • W v)
    (fun v => (spanBound M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (hmodImpl _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hdetImpl)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ adjoinLeSubmodule g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := hPowEqMatrix γ ((hB.idealIdentity_2 γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v hvImpl => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v hvImpl
      have h3 := (hmem _ (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).1).2
      have h4 : spanBound M (sym v) c₀ • W (submoduleInProof_13 γ v) =
        (ε * spanBound M (sym (submoduleInProof_13 γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (submoduleInProof_13 γ v) = (spanBound M (sym v) c₀)⁻¹ • spanBound M (sym v) c₀ • W (submoduleInProof_13 γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [hupImpl, hupImpl, ← ((exactsSubmoduleIdentity g v).2 γ (U.arrGt_2 γ hγ v hvImpl)).2.1] at h5
        have h6Impl := U.arrGt_2 γ hγ v hvImpl
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := symInProof_13 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem evalIdentityIdentity_13 {g : ℕ} (τ : Pt g) : normLeSingle τ = pp (Jm τ) := by
  unfold normLeSingle pp
  rw [add_comm]
  rfl

theorem cardLeR {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : MvPolynomialEvalCondition_13 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : MvPolynomialMetricCondition r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem maxIdentityConn : SubmoduleConditionUniformBounds_2 := by
  intro maxIdentity j2Impl coreInProof_16 t3Impl conn powBoundInProof_184 g
  classical
  obtain ⟨M₀, hM0Impl, hlev⟩ := maxIdentity g
  refine ⟨M₀, hM0Impl, fun M hM hd τ c₀ ⟨differentiableAtGtTop, hs, t1, ht1Impl, hNeInProof⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := hlev M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (τ t)) = τ t := fun t ht => (j2Impl g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, isTranscendenceBasisEqTrdeg (τ t) ∈ submoduleInProof_11 g := fun t ht => by
    show sym _ ∈ pNeEval g
    rw [hsym t ht]
    exact hs t ht
  have hJImpl : ∀ t ∈ ball (0 : ℂ) 1, castAddNatAdd (isTranscendenceBasisEqTrdeg (τ t)) = ofRealIdentity (τ t) := fun t ht => by
    unfold castAddNatAdd
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => isTranscendenceBasisEqTrdeg (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (differentiableAtGtTop p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (isTranscendenceBasisEqTrdeg (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hspImpl, hNormalIdentity, logHeightLeFinrank, s, hind, hdim⟩ := powBoundInProof_184 g _ U (fun t => isTranscendenceBasisEqTrdeg (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1Impl
    exact hNeInProof (by rw [← hsym _ ht1Impl, ← hsym _ hz]; exact congrArg sym this))
  have h3 := t3Impl g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hNormalIdentity (coreInProof_16 g 𝔫).1 logHeightLeFinrank
  refine ⟨𝔫, ⟨hs 0 hz, hspImpl, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hJImpl 0 hz]
    exact hNormalIdentity _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hJImpl 0 hz, ← hJImpl t ht]
    exact (h3 t ht).2.1
  · have h1 := cardLeR s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := cardLeR s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (castAddNatAdd (isTranscendenceBasisEqTrdeg (τ 0))) = normLeSingle (τ 0) := by rw [evalIdentityIdentity_13, castAddNatAdd, hsym 0 hz]
    unfold minpolyIdentity submoduleInProof_2
    rw [← h5]
    beta_reduce at hdim
    omega

end SiegelModularVarieties.SequenceOfBlowupsCondition
