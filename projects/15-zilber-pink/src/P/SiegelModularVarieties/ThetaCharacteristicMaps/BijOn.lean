import P.SiegelModularVarieties.ThetaCharacteristicMaps.LinearMapsOnComplexFunctions
import P.FaltingsHeightBounds.ThetaMapInjectivity.ExistsLift
import P.FaltingsHeightBounds.ThetaTransformationFormula.LamBound2
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights4
import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SchemeSettingImpl
open Arithmetic.AbelianHeights Matrix Complex MvPolynomial

variable {g : ℕ}

theorem minLeLeft : SubmoduleIsHomogeneousCondition := by
  intro g
  obtain ⟨c, hc, h⟩ := arithmeticAbelianHeights_112 g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (castToBlocks_2 g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem keyRename_2 : ZeroLocusEvalCondition_2 :=
  htransHsmoothHdiffHbound (keyRename castToBlocks_2 arithmeticAbelianHeights_112)

theorem matrixEqAdd_24 (τ : Pt g) {Δ : Pt g} (hΔ : Δ.IsSymm) (s : ℂ) :
    matrixInProof_77 τ (s • arithmeticAbelianHeights_19 Δ) = τ + s • Δ := by
  have := matrixIdentity_205 hΔ
  rw [matrixInProof_117] at this
  rw [matrixInProof_77]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem differentiableAtGtMatrix_6 (M : ℕ) {τ : Pt g} (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData g M) :
    DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := sumBoundCard_2 g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem derivEqFderiv_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem spanBoundGt_3 (i : toLexInProof g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => spanBound M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ pNeEval g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => arithmeticAbelianHeights_19 (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [arithmeticAbelianHeights_19, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [arithmeticAbelianHeights_19, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 (Matrix.of τ₀) t) (subMemSubmodule i))
      (arithmeticAbelianHeights_19 (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : arithmeticAbelianHeights_19 (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [arithmeticAbelianHeights_19]
    rw [this]; exact differentiableAtGtMatrix_6 M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ pNeEval g}, spanBound M (Matrix.of τ) i = subringIdentity i *
      expInProof M (matrixInProof_77 (Matrix.of τ₀) (arithmeticAbelianHeights_19 (Matrix.of τ - Matrix.of τ₀))) (subMemSubmodule i) := by
    intro τ hτ
    have := matrixEqAdd_24 (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, spanBoundIdentity_2]
  exact ((h2.comp τ₀ h1).const_mul (subringIdentity i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem univFilterEqDen (h2 : 2 ∣ M) (γ : submoduleAddSubmonoid g) : ∃ (π : toLexInProof g M ≃ toLexInProof g M) (ζ : toLexInProof g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ univFilter_2 g M, T.map π.toEmbedding ∈ univFilter_2 g M) ∧ ∀ τ ∈ pNeEval g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, spanBound M (arithmeticActionImpl γ.1 τ) (π i) = s * ζ i * spanBound M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := addIdentity_549 castToBlocks_2 g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(subMemSubmodule.trans σ.symm).trans subMemSubmodule.symm, fun i => subringIdentity (subMemSubmodule.symm (σ.symm (subMemSubmodule i))) * ζ (σ.symm (subMemSubmodule i)) / subringIdentity i,
    fun i => by rw [div_pow, mul_pow, subringIdentityEqOne, subringIdentityEqOne, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (CharZeroDerivationRankGermData g M) | BijOnCondition M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((toEmbeddingIff T).1 (univFilterIff.1 hT'))
    have e' : T.map ((subMemSubmodule.trans σ.symm).trans subMemSubmodule.symm).toEmbedding = T'.map subMemSubmodule.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (subMemSubmodule c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact univFilterIff.2 (toEmbeddingEqT T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (subMemSubmodule i))
      rw [σ.apply_symm_apply] at this
      have ho := subringIdentityNeZero i
      rw [spanBoundIdentity_2, spanBoundIdentity_2]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show arithmeticActionImpl γ.1 τ = matrixInProof_70 γ.1 τ from rfl, this]
      field_simp

theorem spanBoundNeZero (h4 : 4 ∣ M) (τ : Pt g) (hτ : τ ∈ pNeEval g) : ∃ T ∈ univFilter_2 g M, ∏ i ∈ T, spanBound M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := selUniv g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, univFilterIff.2 (toEmbeddingEqT T hT).1, ?_⟩
  rw [prod_eq, (toEmbeddingEqT T hT).2, spanBoundIdentity_4]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => subringIdentityNeZero i) h

theorem valueEqZero_500 (hJImpl : ∀ τ : Pt g, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0) (τ : Pt g)
    (hτ : τ ∈ pNeEval g) (Δ : Pt g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => spanBound M (τ + t • Δ) i) 0 = s * spanBound M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := hJImpl τ hτ
  have key : ∀ c : CharZeroDerivationRankGermData g M, expInProof M τ c * -s +
      ∑ p, derivExp M τ c p * (2 * Real.pi * I * arithmeticAbelianHeights_19 Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
    have h1 := h i
    simp only [spanBoundIdentity_2, deriv_const_mul_field', ← matrixEqAdd_24 τ hΔ] at h1
    rw [derivEqFderiv_2 (differentiableAtGtMatrix_6 M hτ (subMemSubmodule i))] at h1
    have h2 : ∀ p, derivExp M τ (subMemSubmodule i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) (subMemSubmodule i)) 0 (Pi.single p 1) := by
      intro p
      rw [derivExp, div_mul_cancel₀ _ two_pi_I_ne_zero, ← derivEqFderiv_2 (differentiableAtGtMatrix_6 M hτ (subMemSubmodule i))]
      have : ∀ t : ℂ, matrixInProof_77 τ (t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)) = τ + t • matrixInProof_67 p := by
        intro t
        simp [matrixInProof_77, Pi.single_apply]
      simp only [this]
    have h3 : arithmeticAbelianHeights_19 Δ = ∑ p, arithmeticAbelianHeights_19 Δ p • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (subringIdentityNeZero i) ?_
    rw [mul_add, show ∑ p, derivExp M τ (subMemSubmodule i) p * (2 * Real.pi * I * arithmeticAbelianHeights_19 Δ p) =
      ∑ p, arithmeticAbelianHeights_19 Δ p * (derivExp M τ (subMemSubmodule i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have hvImpl := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (arithmeticAbelianHeights g) => o.elim (-s) fun p => 2 * Real.pi * I * arithmeticAbelianHeights_19 Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : arithmeticAbelianHeights_19 Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hvImpl (some p))).resolve_left two_pi_I_ne_zero
  rw [← matrixIdentity_205 hΔ, h0]
  simp [matrixInProof_117]

omit [NeZero M] in
theorem spanBoundArithmeticAction_2 {γ : submoduleAddSubmonoid g} (h : γ ∈ adjoinLeSubmodule g M) : ∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ.1 τ)) := by
  have hS := castToBlocks_3 g
  have hM := mulIdentity_145 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ from matrixToBlocksFromBlocks g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (arithmeticActionImpl δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (arithmeticActionImpl γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show arithmeticActionImpl (γ * γ⁻¹).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ from matrixToBlocksFromBlocks g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem keyRenameCardHprop : BaseUnivFilterCondition_2 := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := expTsumNonneg g c hc
  obtain ⟨M₂, p₂, h₂⟩ := keyRename_2 g
  obtain ⟨M₃, p₃, h₃⟩ := cardHprop g
  obtain ⟨M₄, p₄, h₄⟩ := hcongEqZeroOrPos g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := arithmeticAbelianHeights_86 g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have mulLePow : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ mulLePow
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨mulLePow, spanBoundGt_3, fun T hT => cardEqPow_5 (univFilterIff.1 hT), univFilterEqDen d2, spanBoundNeZero mulLePow, ?_, ?_, ?_, ?_,
    valueEqZero_500 h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, addBound, zMod_4⟩ => ?_⟩
    obtain ⟨⟨c', k1Impl⟩, k2Impl, k3⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), addBound, zMod_4⟩
    refine ⟨⟨subMemSubmodule.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [spanBoundIdentity_2, norm_mul, subringIdentityEqOne_3, one_mul, Equiv.apply_symm_apply]
    · rw [spanBoundIdentity_2, norm_mul, subringIdentityEqOne_3, one_mul]; exact k2Impl _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => subringIdentityEqOne_3 i, one_mul, spanBoundIdentity_4]
      exact k3 _ ((toEmbeddingIff T).1 (univFilterIff.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toHasDerivAtCondition x) (fun P hSubringGtMvPolynomial => by
        show eval (toHasDerivAtCondition x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, eQImpl⟩ := ValuationSubringIntComputablePred.isFormGtEval (homogeneousComponent_isHomogeneous k P) (toHasDerivAtCondition (g := g) (M := M))
        refine (eQImpl x).trans (hP k Q hQ fun τ hτ => (eQImpl _).symm.trans ?_)
        show eval (toHasDerivAtCondition (spanBound M τ)) _ = 0
        rw [spanBoundIdentity_4]
        exact evalEqAlgebraMap_2 P _ (fun s => hSubringGtMvPolynomial _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (toEmbeddingIff T).1 (univFilterIff.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • spanBound M τ := injectiveInProof_60 (by rw [map_smul, spanBoundIdentity_4]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [cardEqPow_5 (univFilterIff.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, hCardEquiv⟩ := (aevalIff_7 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, hCardEquiv⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (aevalIff_7 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h0Impl, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h0Impl 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := posOfNeZeroNeIff HomBindEvenIffTwoDvdTheory.zIdentityNeIff g M τ c hM d2 hτ
    have k1Impl := e1 0 c'
    have k2Impl := e2 0 c
    rw [mulVec_zero] at k1Impl k2Impl
    have k3 : κ * expInProof M τ c' = h 0 * ε c' * expInProof M τ c' := by
      rw [← e] at k1Impl
      exact (congrFun hCardEquiv c').symm.trans k1Impl
    have k4 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn k3, mul_div_cancel_left₀ _ (h0 0)]
    rw [k4] at k2Impl
    exact k2Impl
  · intro γ hγ
    obtain ⟨τ, hτ, transcendentalAlgebraMap_9⟩ := siegelEqZeroOrPos g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (arithmeticActionImpl γ.1 τ) hτ (castToBlocks_3 g _ _ γ.2 hτ).2
      ((aevalIff_7 _ _).1 (spanBoundArithmeticAction_2 hγ τ hτ))
    let d : submoduleAddSubmonoid g := ⟨δ, hδ⟩
    have hM' := mulIdentity_145 g
    have hfix : matrixInProof_64 (d⁻¹ * γ).1 τ = τ := by
      rw [show matrixInProof_64 (d⁻¹ * γ).1 τ = matrixInProof_64 d⁻¹.1 (arithmeticActionImpl γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show matrixInProof_64 (d⁻¹ * d).1 τ = matrixInProof_64 d⁻¹.1 (matrixInProof_64 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact matrixToBlocksFromBlocks g τ
    have hNumberFieldEqBy : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases transcendentalAlgebraMap_9 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hNumberFieldEqBy, h1, mul_one]; exact hcg
    · right; rw [hNumberFieldEqBy, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem baseInProof_3 : SubringBaseCondition := bijOnInProof_4 keyRenameCardHprop

theorem bijOnInProof_2 (hA : submoduleMatrix_10) : UnivFilterCondition_7 := bijOnInProof_3 keyRenameCardHprop minLeLeft hA

end SiegelModularVarieties.SchemeSettingImpl
