import P.MumfordTateHeights.SymplecticBlockEmbeddings.MatrixIdentity

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem surjectiveMvPolynomial {Q : matrixSymplecticGroup g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ pNeEval g, ofRealIdentity τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have k1Impl := mul_nonsing_inv c u
  have k2Impl := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * k1Impl - c⁻¹ * h2 * c⁻¹ - k2Impl * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * k2Impl
  · linear_combination (norm := noncomm_ring) (-e) * k2Impl * (e * c⁻¹) - h1 * c⁻¹ - b * k1Impl
  · linear_combination (norm := noncomm_ring) d * k1Impl - h2 * c⁻¹

theorem oneLeTrace {Q : matrixSymplecticGroup g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem yEqZero_18 {Q Y : matrixSymplecticGroup g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem matrixBound_250 (h1 : coefficientNormImpl) (𝔫 : Lie g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    ∃ τ₁ ∈ submoduleSubmodule 𝔫 τ, ∀ τ' ∈ submoduleSubmodule 𝔫 τ, (matrixInProof_17 τ₁).trace ≤ (matrixInProof_17 τ').trace := by
  let K : Set (matrixSymplecticGroup g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - ofRealIdentity τ ∈ submoduleInProof_2 𝔫 ∧ Q.trace ≤ (matrixInProof_17 τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(matrixInProof_17 τ).trace) (b := (matrixInProof_17 τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((submoduleInProof_2 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - ofRealIdentity τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((oneLeTrace (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ submoduleSubmodule 𝔫 τ, (matrixInProof_17 τ').trace ≤ (matrixInProof_17 τ).trace → matrixInProof_17 τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [matrixIdentity_255, ((h1 g).1 τ' h.1).1], by rw [matrixIdentity_255]; exact h.2, h'⟩
  obtain ⟨Q, hQ, hminImpl⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := surjectiveMvPolynomial (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show matrixInProof_17 τ₁ = Q by simp [matrixInProof_17, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => hminImpl (hm τ' h' h)) hQ.2.2.2.trans

theorem existsMonicNatDegree (h1 : coefficientNormImpl) (h6Impl : GrpOverDetCondition) (h7 : IsSymmMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_5) {𝔫 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔫 τ)
    (hm : ∀ τ' ∈ submoduleSubmodule 𝔫 τ, (matrixInProof_17 τ).trace ≤ (matrixInProof_17 τ').trace) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔫)
    (ha : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0) : 0 ≤ (J (Fin g) ℝ * (ofRealIdentity τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, a4Impl⟩ := h6Impl g τ h.1
  obtain ⟨-, b1Impl, b2Impl, b3Impl⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := b1Impl Y ha (submoduleIffLinearMap h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ metricStrictBound τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp a4Impl fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have c3Impl := ge_of_tendsto (((by fun_prop : Continuous fun A : matrixSymplecticGroup g ℝ =>
    (J (Fin g) ℝ * (ofRealIdentity τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr tendstoGtAtTop
    have d1 := hm _ ((h8Impl g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((b3Impl 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (b2Impl _ hr).1
    rw [show complexOrderIsSymm τ ((r : ℂ) • s) = r • Y by
      rw [← s2, complexOrderIsSymm, complexOrderIsSymm, xiImpl, xiImpl, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [matrixInProof_17, Function.comp_apply] at d1 ⊢
    generalize ofRealIdentity (grpOverComplexOrder τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = ofRealIdentity τ - r • (ofRealIdentity τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) tendstoGtAtTop)
  rw [mul_add, trace_add] at c3Impl
  linarith

theorem linearIndependentIff (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) (h6Impl : GrpOverDetCondition) (h7 : IsSymmMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_5) (h9Impl : LieSubmoduleSubmoduleCondition) : LieCastCondition :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, prodEqMul⟩ := matrixBound_250 h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h9Impl g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at prodEqMul
  obtain ⟨j1Impl, -, hValuationSubringGtPowerSeries, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have k1Impl : ∀ Z ∈ submoduleInProof_2 𝔫, (toR (derivationInProof t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z hZImpl => by
    have := traceEqZero_4 (Z := toR _) (fun A hA => by rw [← toRIdentity_2, toREqTrace, H A hA, Rat.cast_zero]) hZImpl
    rw [toRIdentity_5, toRIdentity_3, oneApplyCastInjectiveEq, toRIdentity_7, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have analyticAtGtPolynomial : ∀ B, ofRealIdentity τ₁ * (ofRealIdentity τ₁ * B - B * ofRealIdentity τ₁) + (ofRealIdentity τ₁ * B - B * ofRealIdentity τ₁) * ofRealIdentity τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) j1Impl * B - B * j1Impl
  have k2Impl : ∀ Y ∈ submoduleInProof_2 𝔫, ofRealIdentity τ₁ * Y + Y * ofRealIdentity τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : ofRealIdentity τ₁ * (ofRealIdentity τ₁ * Y - Y * ofRealIdentity τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) j1Impl * (Y + Y) - ofRealIdentity τ₁ * ha
    have c1 := existsMonicNatDegree h1 h6Impl h7 h8Impl n1 prodEqMul (mulMemSubmodule_2 n1 hY) (analyticAtGtPolynomial Y)
    have c2 := existsMonicNatDegree h1 h6Impl h7 h8Impl n1 prodEqMul (neg_mem (mulMemSubmodule_2 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, analyticAtGtPolynomial, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have k3 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (mulMemSubmodule_2 n1 (toRMemSubmodule ht)))
    fun Z hZImpl => by rw [traceIdentity_7, k1Impl _ (mulMemSubmodule_2 n1 hZImpl), k2Impl _ (mulMemSubmodule_2 n1 hZImpl) (analyticAtGtPolynomial Z), mul_zero]
  replace hc := congrArg toR hc
  rw [toRIdentity_2, toRIdentity_2] at hc
  have hY := mulMemSubmodule_2 n1 (toRMemSubmodule hA)
  have ha := analyticAtGtPolynomial (toR A)
  have k4 : toR (derivationInProof t) * (ofRealIdentity τ₁ * toR A - toR A * ofRealIdentity τ₁) -
      (ofRealIdentity τ₁ * toR A - toR A * ofRealIdentity τ₁) * toR (derivationInProof t) = 0 := by
    linear_combination (norm := noncomm_ring) k3 * toR A - toR A * k3 - ofRealIdentity τ₁ * hc + hc * ofRealIdentity τ₁
  rw [← sub_eq_zero]
  generalize ofRealIdentity τ₁ * toR A - toR A * ofRealIdentity τ₁ = Y at hY ha k4
  have k5 := k1Impl _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (mulMemSubmodule_2 n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := submoduleIffLinearMap n1.2.1 hY
  rw [← traceIdentity_7, k4, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (ofRealIdentity τ₁ * Y - Y * ofRealIdentity τ₁) -
      (ofRealIdentity τ₁ * Y - Y * ofRealIdentity τ₁) * Y) = 4 • (Yᵀ * matrixInProof_17 τ₁ * Y) by
    rw [matrixInProof_17]
    linear_combination (norm := noncomm_ring) 4 • (s * (ofRealIdentity τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at k5
  exact yEqZero_18 hValuationSubringGtPowerSeries (by simpa [hX.ne'] using k5)

theorem derivationMulIdentity (h1 : coefficientNormImpl) (traceInProof_7 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (toRInProof_4 : LieSubmoduleSubmoduleCondition) (toRInProof_3 : LieSubmoduleSubmoduleCondition_3) : IntermediateFieldAlgebraicCondition_3 :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (h4 g).2.2.2.1 {derivationInProof t}
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨hValuationSubringGtPowerSeries, -, hPowerSeriesGt, -⟩ := (h1 g).1 τ₂ hw.1
  have k := mulIdentity_32 (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((z1Impl A).1 hA.2 _ rfl)) ((submoduleIdentity_4 h4 𝔫 𝔷).ge
    ⟨hw.2, (z2Impl _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((j2Impl.add hPowerSeriesGt).isUnit.mul_left_cancel ?_)
  rw [matrixInProof_17, matrixInProof_17]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (j1Impl - hValuationSubringGtPowerSeries - k)

theorem ltOfLeOfNeSubAddCancel (h1 : coefficientNormImpl) (h4 : ModelSequenceOfBlowupsCondition) (h10Impl : LieValuationPrimesCondition) : PrimesIntegralIdentityCondition := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (h4 g).2.2.2.1 {derivationInProof t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ add_mem (submoduleBound hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((h10Impl g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have k1Impl := (hm.trans e.ge).trans (k 𝔷 ((z2Impl _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have k2Impl := mulIdentity_32 (fun A hA => p.2 A hA ((z1Impl A).1 (k1Impl hA) _ rfl)) hY.1
  have k3 : ofRealIdentity τ₁ * Y + Y * ofRealIdentity τ₁ = 0 := hY.2
  have j1Impl := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) j1Impl * (Y + Y) - ofRealIdentity τ₁ * (k2Impl + k3)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end SiegelModularVarieties.MumfordTateBounds.T
