import P.SiegelModularVarieties.ThetaValueFields.TendstoGtSym
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}

theorem matrixIdentityOneLeMulOfOneLeOfOne (l2Impl : TendstoFilterCondition) (matrixIdentity_5 : ExpSpanBoundCondition) {𝒯 : Finset (Finset (toLexInProof g M))} (lv : MatrixZModCondition g M 𝒯) {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : toLexInProof g M} {β : ℂ → submoduleInProof_9 g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ pNeEval g ∧ spanBound M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖matrixIdentity_3 M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, matrixIdentity_3 M c₀ (sym (β (t * I))) c = 1) :
    valuationSubringInProof_8 β := by
  obtain ⟨c, C, -, H⟩ := matrixIdentity_5 g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖spanBound M τ‖ ≤ B * ‖spanBound M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [matrixIdentity_3, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖spanBound M τ c₀‖ ^ 4 ^ g ≤ B * ‖aevalIdentity_3 M T τ‖ := by
      simp only [matrixIdentity_3, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [castAddNatAdd, submoduleInProof_13, symIdentity_2 (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ h1).1.1]; exact e i j
theorem spanBoundDistinct (maxNumInProof : AnalyticOnNhdSymCondition) {𝒯 : Finset (Finset (toLexInProof g M))} {c' : ℝ} (BsImpl : Base g M c' 𝒯) {c₀ : toLexInProof g M}
    {β : ℂ → submoduleInProof_9 g} {b : submoduleInProof_9 g} (hb : subfieldInProof_3 β b) {x : ℝ → toLexInProof g M → ℂ} {a : toLexInProof g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, spanBound M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = matrixIdentity_3 M c₀ (sym (β (t * I))) c) :
    spanBound M (sym b) c₀ ≠ 0 ∧ ∀ c, spanBound M (sym b) c = spanBound M (sym b) c₀ * a c := by
  have h1 : ∀ c, spanBound M (sym b) c = spanBound M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendstoGtSym maxNumInProof hb _) ((tendstoGtSym maxNumInProof hb _).mul (hx c)) (h.mono fun t ht => by
      change spanBound M _ c = spanBound M _ c₀ * x t c
      rw [ht.2, matrixIdentity_3, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := BsImpl.aevalIdentity_3 _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [BsImpl.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem hNeDerivative (l2Impl : TendstoFilterCondition) {𝒯 : Finset (Finset (toLexInProof g M))} {c' : ℝ} (BsImpl : Base g M c' 𝒯) {τ τ' : Pt g}
    (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) (e : IdealIndRenameBindData (spanBound M τ) (spanBound M τ')) :
    ∃ κ ∈ adjoinLeSubmodule g M, CoreCondition (2 * M) κ.1 1 ∧ τ' = arithmeticActionImpl κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := BsImpl.sep _ h _ h' e
  rcases BsImpl.idealIdentity_2 γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : submoduleAddSubmonoid g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : derivationInProof ε.1 = -1 := by ext i j; simp [ε, derivationInProof, one_apply]
  have a : ∀ x, castToBlocks (derivationInProof ε.1) x = x := fun x => by rw [q]; exact ((l2Impl g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(l2Impl g).1, a, one_smul]⟩),
    ThetaGaloisAction.subalgebraIffIdeal.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, ThetaGaloisAction.subalgebraIffIdeal.1 c, ← map_mul]; simp [ε]
  · rw [e, (l2Impl g).1, (l2Impl g).1, Submonoid.coe_mul, ThetaGaloisAction.mulIdentity_12,
      (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 ε).1).2 τ h).2.2 _ ((l2Impl g).2.1 γ).1, a]

theorem mvPolynomialIffHyperfilter (l2Impl : TendstoFilterCondition) (H : MatrixSubmoduleCondition_2) (maxNumInProof : AnalyticOnNhdSymCondition) (matrixIdentity_5 : ExpSpanBoundCondition) (pu : AlgebraicIndependentValuation) (colIdentity : SubringCharZeroCondition_5) : SubringCharZeroCondition_2 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β mapsToIdentity R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ subringInProof_12 T := fun i => aMembership_5 D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => tendstoGtAtTop_29 pu ((colIdentity g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.colIdentity i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendstoGtAtTop_20 hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, RelativeInequalityAt I c₀ (linearIndependentIff (β i (x * Complex.I))) (spanIff (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (tendstoGtAtTop_3.eventually uMembership_4).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.pts _ ((P.colIdentity i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ prodIdentityAlgebraMapGt φ hξ D.ty⟩
  obtain ⟨expInProof_148, ⟨𝒯, maxIdentity, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, BsImpl⟩ := maxIdentity
  have r1 : ∀ b, subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b → _ := fun b hb =>
    spanBoundDistinct maxNumInProof BsImpl hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have valuationLePow : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.mvPolynomialAeval_4 i false (matrixIdentityOneLeMulOfOneLeOfOne l2Impl matrixIdentity_5 maxIdentity ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and valuationLePow).mono fun x ⟨⟨⟨p1, _, p2, _, _, p3Impl⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (p3Impl c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (p3Impl c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.mvPolynomialAeval_4 i true (matrixIdentityOneLeMulOfOneLeOfOne l2Impl matrixIdentity_5 maxIdentity ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and valuationLePow).mono fun x ⟨⟨⟨_, p1, _, p2, _, p3Impl⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (p3Impl c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (p3Impl c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := spanBoundDistinct maxNumInProof BsImpl hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have e3Impl : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, k1Impl, k2Impl, k3⟩ := hNeDerivative l2Impl BsImpl hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, e3Impl, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, k1Impl, ThetaGaloisAction.expSym.actionInProof k2Impl (Nat.mul_dvd_mul_left 2 expInProof_148), b, e1, hb, ?_⟩
    rwa [submoduleInProof_13, ← k3, symEqV]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, oneMemPow, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := matrixSubmodule_13 H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := bEqAdd hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := addEqMul_26 S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases hZImpl : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c hZImpl)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left hZImpl
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c hZImpl).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff oneMemPow.ne'] at this
    rw [submoduleEqSpanBound hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end SiegelModularVarieties.GaloisOrbitLemmas.R
