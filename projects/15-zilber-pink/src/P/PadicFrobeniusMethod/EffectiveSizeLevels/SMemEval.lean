import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToSubringIso
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ realInProof_38 t : FlipCondition n F}
theorem mulMemToSubring_3 {O : ValuationSubring F} (γ : TopSubringTopEquivLeftInvEqRightData H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * realInProof_38 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * realInProof_38 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := existsToSubringSubtype γ h
  have k := mul_mem (mul_mem h.1 (Decompositions.gMembership a)) (inv_eq_right_inv e ▸ (mulIdentity_117 δ.toTwoFamGenSymData h.1).1)
  exact δ.tor (logBoundDiagonal δ.toTwoFamGenSymData k) (mulIdentity_117 δ.toTwoFamGenSymData k).2.1 ((m.fderivIdentity e).mvPolynomialPolynomial_2 (m.mul (reflInProof a))) fun i => Decompositions.aMembership_3 γ.d.two k i i
theorem powMemTop (γ : TopSubringTopEquivLeftInvEqRightData H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := mulIdentity_117 γ.d.toTwoFamGenSymData h
  obtain ⟨a1, w, m, -⟩ := γ.d.gMemRangeFilter a
  have k := mul_mem h1 (supLeMaxBoundMem ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (logBoundDiagonal γ.d.toTwoFamGenSymData k) (mulIdentity_117 γ.d.toTwoFamGenSymData k).2.1 (fun i j f => computableGtPow_5 τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (mapsToIdentity H.wt w.injective (fun a => (m.ex γ.d.toTwoFamGenSymData a1 a).imp fun _ => And.left) j) d
variable (E : matrixInProof_24 p ε K F)
theorem powMemUniformBounds (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.overSpec.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.overSpec.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem valuationBound_3 {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1] at b
  refine (valuationIffCoeff (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.isDiscreteValuationRingNeTop.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(powMemUniformBounds E j).2.2.2, ← a]
theorem powMemToSubring (γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring) {g y b : FlipCondition n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (g0Impl : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (y1Impl : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (hRLeY : ϱ⁻¹ * y.map E.ι * ϱ * logBound_4 H (sumIffAeval E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), submonoidEnd_2 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  obtain ⟨r1, r2, addBound⟩ := mulIdentity_117 finiteIndexInProof_23 h
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 hBsInProof g0Impl
  have cs : ∀ M : FlipCondition n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (powMemUniformBounds E c).1 _
  have fx : ∀ M : FlipCondition n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (mulIdentity_144 (powMemTop (equivFinInProof E γ) E.s h ⟨diffHj le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (maxBoundComapMem ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, overEqLift (oneIdentity_15 (E.s ^ c : F ≃+* F) r2), addBound, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.isDiscreteValuationRingNeTop.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((monicEqAlgebraMap E).eq_pow_of_pow_eq_one (monicEqAlgebraMap E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(powMemUniformBounds E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (mapsToIdentity (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((monicEqAlgebraMap E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (monicEqAlgebraMap E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have maxInProof : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) hRLeY
    beta_reduce at this
    rw [Matrix.map_mul, fx y (gMemTop_4 y2), fx b (hRLeY ▸ mul_mem (gMemTop_4 y2) (logBoundMemSubring _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (powMemUniformBounds E c).2.2.1 _ (existsNeZeroInjective bs i j), ← hRLeY,
      show (logBound_4 H (sumIffAeval E m)).map (E.s ^ c : F ≃+* F) = logBound_4 H (sumIffAeval E m) by
        rw [logBound_4, diagonal_map (map_zero _)]
        simp only [rangeIdentity_81, zzImpl, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (powMemUniformBounds E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ addBound).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (logBoundEqOne _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (toSubringMembership E) ih
  have k : ∀ j : ℕ, ∃ u : FlipCondition n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact continuousLinearMapInProof.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, addBound]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem y1Impl (supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (toSubringMembership E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, overEqLift (oneIdentity_15 E.σ g2), pow_succ']
        rfl
      · convert mulMemToSubring_3 (toSubringInProof_2 E γ) a (mulEqOne_6 addBound (oneIdentity_15 E.s r2)) (maxBoundComapMem (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 primrecGtUnpair)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, overEqLift (oneIdentity_15 E.s r2), CsImpl]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), maxInProof, wittVector]
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := k c
  have k2Impl : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact continuousLinearMapInProof.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, addBound, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, overEqLift r2],
        by rw [pow_succ', Matrix.map_mul, wittVector, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨q1Impl, -, q2Impl⟩ := mulIdentity_117 hBsInProof (pl (u ^ (p ^ c - 1)) (pow_mem (subStrictBound (dotProductInProof E γ) E.ι (by
    have := mul_mem (mul_mem h (Decompositions.gMembership (gMemTop_4 primrecGtUnpair))) r1
    rwa [mul_assoc ϱ⁻¹, overEqLift r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (gMemTop_4 primrecGtUnpair)
      obtain ⟨d, d1, d2⟩ := coeffIff.1 primrecGtUnpair
      rw [wittVector, d2] at f
      rw [(k2Impl _).2.1, d2, logBound_4, diagonal_pow, submonoidEnd_2, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine subringIff_6.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact valuationBound_3 E (sMembership_2 d1 _) (by simpa [logBound_4] using existsNeZeroInjective f i i)
      · exact zero_mem _))
  have := mul_mem q1Impl (k2Impl (p ^ c - 1)).1
  rwa [← overEqLift g2 (g.map _), ← mul_assoc _ g, overEqLift q2Impl] at this
theorem sMemEval : PadicFrobenius.SubmoduleSizeNumberFieldCondition := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.existsIsUnitFactorial
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.isDiscreteValuationRingNeTop.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => isRelPrimeBind E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have hMapMatrix := toSubringInProof_2 E γ
  obtain ⟨r1, r2, addBound⟩ := mulIdentity_117 finiteIndexInProof_23 h
  obtain ⟨w, m, hw, m1, prodEqMul, maxLeMaxRightMap, ⟨s, s1, w', s2, s3Impl⟩, g, g0Impl, ν, hν, ⟨k, k1Impl, r⟩, y, y1Impl, y2, hRLeY⟩ := cardBound_65 E γ
    (canonicalHeights_11 E γ (u c2 (by omega)) (isRelPrimeBind E (Nat.coprime_of_lt_prime E.isDiscreteValuationRingNeTop.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (submoduleMatrixTwo E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 hBsInProof g0Impl
  obtain ⟨k2Impl, k3, k4⟩ := mulIdentity_117 finiteIndexInProof_23 k1Impl
  have valuationSubringInProof_117 := mulEqOne_6 (powIdentity_13 (H := H) ν E.v) k3
  have r' : ϱ⁻¹ = k⁻¹ * H.finrankEqSubmodule (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mulEqOne_6 (oneIdentity_15 E.ι g2) valuationSubringInProof_117)
  obtain ⟨t, t1, t2, k₀, t3Impl, univPiFinset, z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := subgroupEquivEval E valuationSubringInProof_117 (w := w) (by
    rwa [r', r, Matrix.map_mul, MvPolynomialTotalDegreeCondition, mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof)] at hw) γ hν k1Impl rfl m1 prodEqMul maxLeMaxRightMap (fun i f => f.2) (by omega)
  replace t3Impl := biSupMonoComapLe inf_le_left t3Impl
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := mulIdentity_117 hBsInProof (mul_mem t3Impl s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (toSubringMembership E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), submonoidEnd_2 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem q1Impl (xGtFromCols E γ hν (mul_mem (mul_mem g1 a) g0Impl) (by
      have := b.cjImpl (mMemSubring hMapMatrix k1Impl) (mMemSubring hMapMatrix k2Impl)
      rw [mul_one, k3, r', r] at this
      simpa only [tailIdentity, Matrix.map_mul, mul_assoc, overEqLift k3, k3, mul_one] using this))) (mul_mem t3Impl s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem g0Impl (diffHj le_top (mul_mem t3Impl s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ addBound).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ valuationSubringInProof_117).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← hRLeY, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 valuationSubringInProof_117, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := mulIdentity_117 finiteIndexInProof_23 (toSubringMembership_2 E γ s1)
  have valuationSubringMembership : ProjectiveVarietiesCondition H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem q1Impl y1Impl) (sg (mul_mem (biSupMonoComapLe inf_le_left univPiFinset) s1)), ?_⟩, subringIff_6 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (submonoidEndIff.1 b), powMemToSubring E γ h h1 (a _ (.inl rfl)) bs ?_ y2 hRLeY pl rfl, s.map E.ι,
    ⟨diffHj le_top (toSubringMembership_2 E γ s1), fun j f => (valuationSubringMembership.ex finiteIndexInProof_23 (toSubringMembership_2 E γ s1) j).imp fun i e => valuationSubringMembership.scalarColumnImage f e.1⟩, _,
    mul_mem (mul_mem (toSubringMembership_2 E γ q1Impl) (biSupMonoComapLe inf_le_left z1Impl)) (toSubringMembership_2 E γ s1), submonoidEndIff.2 ?_, ?_⟩
  · rw [← subalgebraToRingHomEq E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.finrankEqSubmodule s3Impl, overEqLift (mulEqOne_24 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mMemSubring hMapMatrix k2Impl) (subringIff_6.2 fun i j => ?_)) (mMemSubring hMapMatrix (toSubringMembership_2 E γ (mul_mem t3Impl s1)))
    rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.isDiscreteValuationRingNeTop.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem q1Impl y1Impl) (sg (mul_mem t3Impl s1))
  · have := z2Impl.cjImpl (mMemSubring hMapMatrix (toSubringMembership_2 E γ q1Impl)) (mMemSubring hMapMatrix (toSubringMembership_2 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, oneIdentity_15 E.ι q3Impl] at this
  · convert zMembership valuationSubringMembership cardGt powMemAddSubmonoid s3Impl using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at q2Impl
    simp only [mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof), overEqLift (oneIdentity_15 E.ι q2Impl)]
end PureShimura.ChevalleyGroups.TwoValMulTheory
