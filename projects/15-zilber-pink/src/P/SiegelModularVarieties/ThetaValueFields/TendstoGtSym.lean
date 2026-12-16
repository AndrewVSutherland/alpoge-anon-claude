import P.SiegelModularVarieties.ThetaValueFields.InlInrAbel
import P.SiegelModularVarieties.ThetaValueFields.CenterInvariant
import P.SiegelThetaBounds.ThetaCharacteristics.ValuationBound2
import P.SiegelModularVarieties.ThetaValueFields.Monotone
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}

theorem bEqAdd (hM : 0 < M) (h4 : 4 ∣ M) (b : LtImpl g) : ∃ (c : toLexInProof g M) (b₀ k : LtImpl g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem addEqMul_26 {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : LtImpl g → F} (S : EvenAevalIdentityValuationData (2 * l) ζ u) (b k : LtImpl g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.mapsToIdentity (l • b) k]; congr 1; module⟩
theorem submoduleEqSpanBound (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : toLexInProof g M} {b : LtImpl g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : Pt g) : submoduleInProof_74 (2 * l) τ ((l : ℤ) • b) = spanBound M τ c := by
  rw [submoduleInProof_74, spanBound]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem matrixIdentityIdentity_8 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : toLexInProof g M} {b : LtImpl g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : toLexInProof g M) (τ : Pt g) : detNeAlgebraMap l c₀ τ ((l : ℤ) • b) = matrixIdentity_3 M c₀ τ c := by rw [detNeAlgebraMap, submoduleEqSpanBound hM hl h, matrixIdentity_3]
theorem matrixSubmodule_13 (H : MatrixSubmoduleCondition_2) {l : ℕ} (hl : 0 < l) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    EvenAevalIdentityValuationData (2 * (l : ℤ)) (matrixInProof_49 (2 * l)) (submoduleInProof_74 (2 * l) τ) ∧ subgroupInProof_19 (2 * (l : ℤ)) (submoduleInProof_74 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem matrixSubgroup (H : MatrixSubmoduleCondition_2) {l : ℕ} (hl : 0 < l) (c₀ : toLexInProof g M) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    EvenAevalIdentityValuationData (2 * (l : ℤ)) (matrixInProof_49 (2 * l)) (detNeAlgebraMap l c₀ τ) := by
  have : detNeAlgebraMap l c₀ τ = fun a => (spanBound M τ c₀)⁻¹ * submoduleInProof_74 (2 * l) τ a := by ext a; rw [detNeAlgebraMap, div_eq_inv_mul]
  rw [this]; exact hPowIdentity_8.mulGt_6 (matrixSubmodule_13 H hl hτ).1 _
theorem powMembership_36 {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : LtImpl g → F}
    (S : EvenAevalIdentityValuationData (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : LtImpl g) (c : toLexInProof g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => IntegralClosureBounds.aMemO_5.2 fun O _ => (O.valuation_le_one_iff _).1 (hPowIdentity_8.oneIdentity_31 _ S h0 k).le,
    fun a => IntegralClosureBounds.aMemO_5.2 fun O hO => (O.valuation_le_one_iff _).1 (hPowIdentity_8.oneLePow_12 _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := bEqAdd hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := addEqMul_26 S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, hPowIdentity_8.oneIdentity_31 _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (IntegralClosureBounds.aMemO_5.1 (h b c hc) O hO)

theorem mvPolynomialIff_36 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ subringInProof_12 T := by
  rw [IntegralClosureBounds.isIntegralIffPolynomial, IntegralClosureBounds.aMemO_2]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem mvPolynomialAevalMem {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : subringInProof_12 T →+* ℂ) {a : L} (h : a ∈ subringInProof_12 T) :
    val φ a ∈ subringInProof_12 fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := mvPolynomialIff_36.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (subringInProof_12 T) fun x =>
    mvPolynomialIff_36.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (subringInProof_12 T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((IntegralClosureBounds.valInProof φ (IntegralClosureBounds.aMembershipSubringMembershipMem T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine mvPolynomialIff_36.1 ⟨P, hP, ?_⟩
  rw [h2, IntegralClosureBounds.valInProof φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem prodIdentityAlgebraMapGt {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : CardZModCondition g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : PrimrecPrimrecRelCondition g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← IntegralClosureBounds.prodIdentity_4 φ T fun c _ => hξ _, ← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (prod_mem fun c _ => hξ _), h2, IntegralClosureBounds.valuationEqOne]
    · rw [← IntegralClosureBounds.prodIdentity_4 φ T fun c _ => hξ _, ← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (prod_mem fun c _ => hξ _), h3, IntegralClosureBounds.valuationEqOne]
    · exact (congrArg (val φ) h4).trans (IntegralClosureBounds.valuationBound_11 φ (hξ _) (hξ _))
    · exact (IntegralClosureBounds.valuationBound_11 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (h6Impl c hc)).trans (IntegralClosureBounds.valueEqZero_2 φ), fun c hc => ⟨?_, ?_⟩, h8Impl⟩
    · rw [← IntegralClosureBounds.valuationEqUnder φ (hξ _), ← IntegralClosureBounds.valuationEqUnder φ (hξ _), ← IntegralClosureBounds.algebraMapInProof_2 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (hξ _), (h7 c hc).2, IntegralClosureBounds.valuationEqOne]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem algebraicIndependentIffLinear : AnalyticOnNhdPolynomialCondition r y f ↔ AnalyticOnNhd ℂ f HsInProof ∧ ∀ u ∈ HsInProof, f u ∈ subringInProof_12 (mvPolynomialEqLam r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => mvPolynomialIff_36.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, ThetaGaloisAction.monicEqZero_7
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => mvPolynomialIff_36.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (ThetaGaloisAction.differentiableInProof_7.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem mulGt_13 (h : AnalyticOnNhdPolynomialCondition r y f) (h' : AnalyticOnNhdPolynomialCondition r y f') : AnalyticOnNhdPolynomialCondition r y fun u => f u * f' u :=
  algebraicIndependentIffLinear.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((algebraicIndependentIffLinear.1 h).2 u hu) ((algebraicIndependentIffLinear.1 h').2 u hu)⟩
theorem subGt_10 (h : AnalyticOnNhdPolynomialCondition r y f) (h' : AnalyticOnNhdPolynomialCondition r y f') : AnalyticOnNhdPolynomialCondition r y fun u => f u - f' u :=
  algebraicIndependentIffLinear.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((algebraicIndependentIffLinear.1 h).2 u hu) ((algebraicIndependentIffLinear.1 h').2 u hu)⟩
theorem powGt_15 (h : AnalyticOnNhdPolynomialCondition r y f) (k : ℕ) : AnalyticOnNhdPolynomialCondition r y fun u => f u ^ k :=
  algebraicIndependentIffLinear.2 ⟨h.1.pow k, fun u hu => pow_mem ((algebraicIndependentIffLinear.1 h).2 u hu) k⟩
theorem analyticOnNhdConstIsOpenLtGt (q : ℚ) : AnalyticOnNhdPolynomialCondition r y fun _ => (q : ℂ) := algebraicIndependentIffLinear.2 ⟨analyticOnNhd_const, fun _ _ => IntegralClosureBounds.subringMembership_4 _ q⟩
theorem isOpenLtContinuousConst (h : AnalyticOnNhdPolynomialCondition r y f) (e : ∀ u ∈ HsInProof, f u = f' u) : AnalyticOnNhdPolynomialCondition r y f' :=
  algebraicIndependentIffLinear.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (algebraicIndependentIffLinear.1 h).2 u hu⟩
theorem powGt_30 {q : ℚ} (h : TendstoComapCondition f q) (k : ℕ) : TendstoComapCondition (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← ThetaGaloisAction.powEqMul_4]; congr 2; push_cast; ring
theorem tendstoGtAtTop_3 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendstoGtAtTop_20 {q : ℚ} (h : TendstoComapCondition f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [ThetaGaloisAction.expIdentity_10, mul_assoc]
  have := (h.comp tendstoGtAtTop_3).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (ThetaGaloisAction.valueNeZero _)
theorem cNeTendsto (h : TendstoComapCondition f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp tendstoGtAtTop_3).congr fun t => by simp [ThetaGaloisAction.oneIdentity]⟩
theorem tendstoGtAtTop_29 (pu : AlgebraicIndependentValuation) (h : AnalyticOnNhdPolynomialCondition r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ HsInProof, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := cNeTendsto a; ⟨c, b⟩
    · exact ⟨0, tendstoGtAtTop_20 a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((tendstoGtAtTop_3.eventually uMembership_4).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem symIdentity_2 {τ : Pt g} (h : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j; simp only [sym, isTranscendenceBasisEqTrdeg, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem symEqV (v : submoduleInProof_9 g) : isTranscendenceBasisEqTrdeg (sym v) = v := by ext p; simp [sym, isTranscendenceBasisEqTrdeg, p.2]
theorem tendstoGtSym (maxNumInProof : AnalyticOnNhdSymCondition) {β : ℂ → submoduleInProof_9 g} {b : submoduleInProof_9 g} (h : subfieldInProof_3 β b) (x : idealMvPowerSeries_2 g → ℚ) :
    Tendsto (fun t : ℝ => polynomialMvPolynomial (sym (β (t * I))) x) atTop (𝓝 (polynomialMvPolynomial (sym b) x)) :=
  (maxNumInProof g x b h.1).continuousAt.tendsto.comp h.2

end SiegelModularVarieties.GaloisOrbitLemmas.R
