import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.SectionEvaluation.SeparableHT
set_option autoImplicit false

open ThetaCharacteristics.K ExplicitAbelianVarieties ExplicitAbelianVarieties.RelativeFormImpl in
theorem CanonicalHeights.P.canonicalHeights_17 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (tr : ExplicitAbelianVarieties.NumberFieldValuationIdentity) (add : ExplicitAbelianVarieties.RelativeFormImpl.AlgebraicNumbersMatrixCondition) (clear : ExplicitAbelianVarieties.RelativeFormImpl.AvoidsCenters)
    (least : ExplicitAbelianVarieties.RelativeFormImpl.LogHeightFinrankCondition) (monic : ExplicitAbelianVarieties.RelativeFormImpl.NumberFieldCardCondition_15) : CanonicalHeights.LogFinrankCondition := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, submatrixInProof, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : nNeValuation M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold nNeValuation
    rw [show weierstrassPIdentity (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at submatrixInProof
  obtain ⟨d, d0, hd⟩ := CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.valuationEqAeval x hx (clear L _ x).1
  obtain ⟨m, m0, hm, zilberPinkConjectureEqToL⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, algebraMapIdeal, hOneMulVecIdentity, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : CanonicalHeights.Q)) m z.pNeEval (CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.rep _ d0 submatrixInProof)
    fun b => ⟨(hd b).1.map (algebraMap L CanonicalHeights.Q).toIntAlgHom, fun e => zilberPinkConjectureEqToL b fun e' => e (congrArg Subtype.val e')⟩
  choose v mvPolynomialInProof_9 hvImpl ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.valuationEqAeval (v i) (hvImpl i) (clear L _ (v i)).1
  have e : ∀ i, hNeBoundedDegree (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : CanonicalHeights.Q)) * hNeBoundedDegree (v i) := fun i =>
    CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.rel (algebraMap L CanonicalHeights.Q) (c i) (v i) _
  have s := fun i => CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.totalDegreeEqAeval_2 (d := MvPolynomial.C (c i : CanonicalHeights.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (mvPolynomialInProof_9 i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (toLexInProof (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.contDiffAtEqFderiv_2 (G := G) le_rfl).trans (canonicalHeights_6.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (canonicalHeights_6.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize CanonicalHeights.mapDomainEqDegree 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.isNonarchimedeanIff Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, algebraMapIdeal, fun t a => (isIntegral_natCast n).mul (hOneMulVecIdentity t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.castGtNeSec n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).fueterPolyaConjectureStatement, CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.natDegreeBound _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.natDegreeBound _ h3⟩
  · have := CanonicalHeights.P.UnitMulIntegralNormalizationEvalTheory.pNeNatDegree (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
