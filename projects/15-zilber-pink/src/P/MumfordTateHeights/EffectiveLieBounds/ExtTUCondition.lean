import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.MumfordTateHeights.EffectiveLieBounds.PjTgt
import P.MumfordTateHeights.EffectiveLieBounds.MvPolynomialTotalDegreeCondition
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem extMatrixCondition : Ext → ContainsSpecialLinearSubCondition_3 → ContainsSpecialLinearSubmodule_6 → ContainsSpecialLinearMatrixCondition_2 → MatrixCondition_42 → ContainsSpecialLinearCondition_18 := by
  intro E hO hR hS hK g r R₀ hAckBound hg hr
  obtain ⟨isAdicCompleteSpan, subInProof_39, hO⟩ := hO r R₀ hAckBound hr
  obtain ⟨matrixInProof_11, matrixInProof_86, hR⟩ := hR g r R₀ hAckBound hg hr
  obtain ⟨cS, matrixOfApply, hS⟩ := hS g r R₀ hAckBound hg hr
  have b1Impl := ConstLtTwoPowSelfCondition.idImpl.pow matrixInProof_11
  have b2Impl := ((ConstLtTwoPowSelfCondition.const 2).mul (ConstLtTwoPowSelfCondition.idImpl.pow isAdicCompleteSpan)).mul (b1Impl.mul b1Impl)
  obtain ⟨c, toAffinePoint, hc⟩ := (((((ConstLtTwoPowSelfCondition.const 2).mul b2Impl).mul b2Impl).add ((b1Impl.add (ConstLtTwoPowSelfCondition.const 2)).pow cS)).add ConstLtTwoPowSelfCondition.idImpl).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 11) hAckBound (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  clear b1Impl b2Impl
  refine ⟨c, toAffinePoint, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, sizeInProof, modelInProof_3, lieInProof_5⟩ := E.matrixIdentity_5
  obtain ⟨D₀, χ, hTgt_12, hTgt_6, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, IdealBindTheory, pj, hB⟩ := hR (rankLeMinpoly T) mm.src.2 B Y t.2.2.1 fun w h => vMembership_3 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (matrixInProof_4 w)) _ (fun a x => by
      have := submoduleMatrixMembership (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [ThetaGaloisOrbits.G.matrixIdentity_79] at this) _ (((lieInProof_5 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, lieComap, B', addLtR, st, s1, s2, hB'⟩ := hS (rankLeMinpoly T') mm.tgt.2 D P' pj'
  obtain ⟨z1Impl, k⟩ := subalgebraCast_5 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hTgt_12.ne'
  have hq : ∀ X : subalgebraInProof_3 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => aMemU (K := ℚ) (ho ℚ X x)
  have subalgebraInProof_26 : ∀ X : subalgebraInProof_3 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have subIsSymm : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℚ, (subringSubalgebra ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, subgroupRingAut D P' a → subgroupRingAut D P' b → subringSubalgebra ℚ a b ∈ L := fun a b x y =>
    subalgebraInProof_26 _ (subIsSymm a b) fun i j => z1Impl _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, addBound⟩ : ∃ pr : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] OptimalSubvarieties.subringInProof_9 g r ℚ, (∀ w, subgroupRingAut D P' (pr w)) ∧
      (∀ w, matrixInProof_44 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, MvPolynomialIsHomogeneousCondition_2 1 w → MvPolynomialIsHomogeneousCondition_2 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • matrixInProof_44 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact matrixCastRingHom pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, matrixInProof_44 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact matrixIdentity_157 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (lieInProof_5 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, mvPolynomialEqMul_2⟩ := mulMembershipEqMorGt E (one_mem _) p hs mm.tgt
  have cjImpl := (modelInProof_3 g r _ (mulMembership_2 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : matrixSymplecticGroup g ℚ) = 1 from ThetaGaloisOrbits.G.matrixEqOne_14, Matrix.one_mul] at v1 mvPolynomialEqMul_2
  generalize castToBlocks (mulMembership 1 p s) T' = T₁ at hw n₁ v1 mvPolynomialEqMul_2 cjImpl
  have a₁ := ((sizeInProof g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (lieInProof_5 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, hvImpl, hss⟩ := ((lieInProof_5 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, analyticAtIdentity (c : ℚ) 0 (v + (c : ℚ) • p) (X + subringSubalgebra ℚ p v + (2 * c : ℚ) • s) ∈ OptimalSubvarieties.subDep T₁ →
      analyticAtIdentity (c : ℚ) 0 v X ∈ lieInProof_2 ⊥ T' := fun c v X h => (cjImpl _).2 (by
    rw [mulMembershipEqAdd E (one_mem _) p hs c ThetaGaloisOrbits.G.filterUpwardsEventuallyGeAtTopGt]
    simpa [reindexIdentity, lieInProof_2] using le_sup_left (b := detNeAlgebraMap g ⊥) h)
  have hComapEqHB : valuationEqOne_3 (OptimalSubvarieties.subDep T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (derivationInProof γ.1)) := fun v h => (hB' v).2 (matrixIff_8.2
    (sub_eq_zero.1 (Matrix.ext fun i j => xEqZero_22 fun N inlInr_2 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-subringSubalgebra ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((iffMkIffToC E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N inlInr_2
      obtain ⟨x, hx⟩ := (detIff.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : subInProof_7 (OptimalSubvarieties.subDep T₁) ≤ L := fun S h => subalgebraInProof_26 S (t₁.2.1 S h) fun i j => xEqZero_22 fun N inlInr_2 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((iffMkIffToC E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N inlInr_2
    simpa using e _ (hχ i j).2.2.2
  have g0Impl := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [valueEqZero_72, submatrixIdentity_2] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at g0Impl
  obtain ⟨w, vAddRingChar⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have wbImpl : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← vAddRingChar, map_sub]; abel
  have mulIdentity_9 : MvPolynomialIsHomogeneousCondition_2 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := g0Impl 1 one_pos
    have := ((hb.mulIdentity_10 pj.1 (one_dvd _)).intermediateFieldGt (addBound b hb)).add ((hz.evalLePow pj.1).mulIdentity_10 pj.1 (by simp))
    nth_rewrite 1 [wbImpl b z 1 e] at this
    simpa using this
  have DDImpl := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, eXImpl⟩ : ∃ X, -((2 : ℚ) • s) + subringSubalgebra ℚ (-p) w = X := ⟨_, rfl⟩
  have nonnegativeStarIdentity : X.IsSymm := eXImpl ▸ (hs.smul _).neg.add (subIsSymm _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have hMulEqDetIff : MvPolynomialIsHomogeneousCondition_2 (D * D) Ω := eΩ ▸ detIff.2 ⟨DDImpl, fun i j => by
    obtain ⟨q, q0, V, eVImpl⟩ := existsDenDetIff (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := g0Impl q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.mulIdentity_10 DDImpl (one_dvd _)).add ((((MvPolynomialIsHomogeneousCondition_2.int V).bkImpl hz).evalLePow pj.1).mulIdentity_10 DDImpl (by simp))).intermediateFieldGt
      (mulIdentity_9.bkImpl (addBound b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + subringSubalgebra ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • subringSubalgebra ℚ (V.map Int.cast) z - subringSubalgebra ℚ w (pr b)) -
        subringSubalgebra ℚ (pr (-p)) (pr b) := by
      rw [← eXImpl, eVImpl]
      exact powEqMul_8 (wbImpl b z q e) vAddRingChar _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, z1Impl _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, supportEqUpdate, polynomialEqMvPolynomial⟩ : ∃ c₀ : subalgebraInProof_3 r ℚ, c₀.IsSymm ∧ MvPolynomialIsHomogeneousCondition_2 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      hMulEqDetIff.evalLePow (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X nonnegativeStarIdentity)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have subringInProof_509 := ((E.fr.hL2 g).2.1 γ).1
  have hSymplecticGroupIdentity_3 := SymplecticGroup.mem_iff'.1 subringInProof_509
  have triImpl : ConstVarSaturationData lieComap B' L := ⟨addLtR.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det subringInProof_509)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det subringInProof_509)] at y ⊢
    change subalgebraInProof_113 _ _ ∈ L
    rw [subalgebraIdentity_13 (hSymplecticGroupIdentity_3.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, existsSubringSubmodule⟩ := mulMembershipEqMorGt E subringInProof_509 (derivationInProof γ.1 * -w) sc.neg mm.tgt
  have y0Impl : morGt T' + matrixInProof_23 ℝ (-w) ∈ submoduleMatrix_6 ℝ (B'.comap (mulLeftLinearMap _ ℚ (derivationInProof γ.1))) := by
    have := add_mem (submoduleMatrixBound_2 hComapEqHB hvImpl) (submoduleMatrixMembership (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show matrixInProof_4 p = matrixInProof_23 ℝ p from rfl, ← ThetaGaloisOrbits.G.matrixIdentity_179, show p + pr (-p) = -w by rw [← vAddRingChar]; abel] at this
  have q1Impl : matrixInProof_4 (derivationInProof γ.1 * -w) = toR (derivationInProof γ.1) * matrixInProof_23 ℝ (-w) := ThetaGaloisOrbits.G.matrixIdentity_79 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, lieComap, B', mulMembership_2 E subringInProof_509 _ sc.neg, mulMembership_17 ((MvPolynomialIsHomogeneousCondition_2.int γ.1).mulIdentity_10 supportEqUpdate.1 (one_dvd _))
    (((MvPolynomialIsHomogeneousCondition_2.int γ.1).mul mulIdentity_9.existsCharZeroIsAlgClosed).mulIdentity_10 supportEqUpdate.1 ⟨2 * D₀ * D, by ring⟩) supportEqUpdate.existsCharZeroIsAlgClosed,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨triImpl, wordInProof s1 up, wordInProof s2 up, wordInProof t.2.2.2 (by omega)⟩, ((lieInProof_5 g r _ n₂).2.1 _ _ _ triImpl).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact addLtR, ?_, ?_⟩⟩
  · rw [v2, q1Impl, ← Matrix.mul_add]
    exact vMembership_3 (mulLeftLinearMap _ ℝ (toR (derivationInProof γ.1))) _ (fun a x => by
      have := submoduleMatrixMembership (K := ℝ) (U := B') (A := derivationInProof γ.1 * a) x
      rwa [ThetaGaloisOrbits.G.matrixIdentity_79] at this) _ y0Impl
  · have b1Impl : subringSubalgebra ℝ (matrixInProof_23 ℝ (pr (-p))) (morGt T' + matrixInProof_23 ℝ (-w)) ∈ submoduleMatrix_6 ℝ L := vMembership_3 (subringSubalgebra ℝ _) _
      (fun a x => matrixEqSubringSubalgebra (K := ℝ) _ a ▸ submoduleMatrixMembership (bL _ a (r1 _) ((hB' a).1 x))) _ y0Impl
    have b2Impl := add_mem (submoduleMatrixBound_2 lL hss) (ThetaGaloisOrbits.G.matrixIffSubmoduleMatrix.2 (add_mem (submoduleMatrixMembership (K := ℝ) polynomialEqMvPolynomial) (Submodule.smul_mem _ (2 : ℝ)⁻¹ b1Impl)))
    have b3Impl : bkImpl (toR (derivationInProof γ.1) * matrixInProof_23 ℝ (-w)) (toR (derivationInProof γ.1) * morGt T') = subringSubalgebra ℝ (matrixInProof_23 ℝ (-w)) (morGt T') :=
      (subalgebraIdentity_13 (k := 1) (by
        have := congrArg (matrixInProof_23 ℝ) hSymplecticGroupIdentity_3
        rw [ThetaGaloisOrbits.G.matrixIdentity_79, ThetaGaloisOrbits.G.matrixIdentity_79, ThetaGaloisOrbits.G.matrixIdentity_96] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [existsSubringSubmodule, q1Impl, b3Impl, powEqEquivPerm vAddRingChar eXImpl, ← add_assoc, ← mvPolynomialEqMul_2]
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 matrixIdentity_79 matrixIdentity_131 matrixIdentity_100 matrixIdentity_96 lieInProof_8 wMembership subInProof_131 IBImpl SubmoduleSubmoduleLieCondition_4 frameInProof matrixInProof_89 matrixInProof_60 matrixOneApply)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem extInProof_79 (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition) : Ext → ContainsSpecialLinearSubring_2 → subringMvPowerSeries → ContainsSpecialLinearElimCard_3 := by
  intro E hS hD g r R₀ hR hg hr
  have F : frameInProof := ⟨E.fr.hL1Impl, E.fr.hL2, E.matrixIdentity_5.1, E.matrixIdentity_5.2.1, E.matrixIdentity_5.2.2.1, E.matrixIdentity_5.2.2.2.1, E.matrixIdentity_5.2.2.2.2.1, E.matrixIdentity_5.2.2.2.2.2.1, modelInProof_5, hCardBound_3⟩
  obtain ⟨cS, matrixOfApply, hS⟩ := hS g R₀ hR hg
  have pPImpl := (((ElimInlCondition_2.const (Fintype.card (idealMvPowerSeries_2 g))).add ElimInlCondition_2.starIdentity).add (((ElimInlCondition_2.idImpl.pow 2).add ElimInlCondition_2.starIdentity).pow cS)).add ElimInlCondition_2.idImpl
  obtain ⟨c, toAffinePoint, hc⟩ := ((pPImpl.pow 9).add (((ElimInlCondition_2.starIdentity.mul pPImpl).mul pPImpl).mul ((ElimInlCondition_2.starIdentity.mul ElimInlCondition_2.idImpl).mul ElimInlCondition_2.idImpl))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨c, toAffinePoint, fun X T m ⟨γ, N, hγ, hN, addBound_2⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, hSymplecticGroupIdentity, smImpl, eeImpl, e0, C⟩ := subringIdentity_10 E F (F.arithmeticActionIdentity_24 m hγ).1 addBound_2
  obtain ⟨k, neBotIffMemIff, α, s, ⟨D, A, D0Impl, IdealBindTheory, bAImpl, eA⟩, e⟩ := hS _ ε smImpl eeImpl C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le neBotIffMemIff
  have dg : (diagonal fun i : idealMvPowerSeries_2 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← castAddEqOne k g₁, mul_add, tagEq (diagonalIdentity_5 _ _), tagEq (diagonalIdentity_5 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans onePointIdentity_2) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (idealMvPowerSeries_2 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, modelLie, B₁, eT, t, r1⟩ := mulMembershipEqMorGt_2 E F hD (P := P) C s e D0Impl
    (IBImpl.up (show IBImpl ((N ^ 2 + 2) ^ cS) _ from ⟨A, bAImpl, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := mulMembership_2 E s (0 : OptimalSubvarieties.subringInProof_9 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, mulMembership α 0 0 * β * derivationInProof γ.1,
    _, T₀, m₀, T₁, m₁, modelLie, B₁, _, mulMemMulVecMulVec (mulMemMulVecMulVec p pβ) (F.natDegreeEqEval hγ),
    ((mulMembership_17 ⟨D0Impl, A, eA⟩ (matrixInProof_496 D0Impl) (matrixInProof_496 D0Impl)).mul hSymplecticGroupIdentity).mul (MvPolynomialIsHomogeneousCondition_2.int γ.1), ?_, ?_, offElim t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : matrixSymplecticGroup 0 ℚ) 0, onePointIdentity_2, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have inlInr_2 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have submoduleInProof_24 := inlInr_2.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change castToBlocks _ T = _
    rw [((F.modelInProof _ r T m).2.2.2 _ (F.natDegreeEqEval hγ)).2.2 _ (mulMemMulVecMulVec p pβ), ← F.arithmeticActionIdentity_9,
      ((F.modelInProof _ r _ (F.arithmeticActionIdentity_24 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem extTUCondition : Ext → TUCondition → submoduleField → ContainsSpecialLinearSubCondition_6 → ContainsSpecialLinearCondition_18 → subringMvPowerSeries → ContainsSpecialLinearElimCard_3 → ElimCardContainsSpecialLinear_3 → ElimCardContainsSpecialLinear_4 → SubLieTConditionCondition → ThetaGaloisOrbits.ElimCardContainsSpecialLinear_2 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, submoduleInProof_8, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.maxIdentity.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, discriminantDerivDeriv, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! countablePolynomial matrixInProof_86 hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! algebraMapInProof bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! countableAlgebraicNumbers bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, b1Impl, h1⟩ : ∃ c1 ≤ SiegelOptimalBounds.E 13 R₀, ∀ a ≤ g, countablePolynomial a + algebraMapInProof a + countableAlgebraicNumbers a + cH + Fintype.card (elimAddCases a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := matrixInProof_86 a ha
      have x2Impl := bL a ha
      have powBoundInProof_2 := bQ a ha
      have powBoundInProof_8 := ha.trans hg
      exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 12) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))⟩
  have pYImpl := (ElimInlCondition_2.idImpl.add ElimInlCondition_2.starIdentity).pow cN
  have pV := (pYImpl.add ElimInlCondition_2.starIdentity).pow c1
  obtain ⟨c, toAffinePoint, hc⟩ := ((((ElimInlCondition_2.const c1).mul (pV.mul (pV.add ElimInlCondition_2.ackMembership))).add (pV.mul pV)).add
    ((((pYImpl.mul pV).add ((pV.add pYImpl).add (((ElimInlCondition_2.ackMembership.add ElimInlCondition_2.idImpl).add ElimInlCondition_2.starIdentity).pow c1))).add ElimInlCondition_2.starIdentity).pow c1)).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  clear matrixInProof_86 bL bQ bN discriminantDerivDeriv b1Impl
  refine ⟨c, toAffinePoint, fun X T k _ y logLeSubmodule hT comapInProof => ?_⟩
  clear toAffinePoint hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, IdealBindTheory, eα, t, ad, hvImpl, ins⟩ := hN X T hT.1 comapInProof
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, valuationLtOne⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, hTgt_8⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, hTgt_15⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change castToBlocks α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, modularFormEta, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad hvImpl
  have := p₂.2.1
  have := existsNumberFieldFinrank k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl IdealBindTheory (by omega)
  have primrecGtUnpair := up X Y (countablePolynomial g₁) le_rfl le_rfl (by omega)
  have hX := (hc X logLeSubmodule).2
  beta_reduce at hX
  have valueEqZero_27 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 primrecGtUnpair valueEqZero_27 hX1
  refine ⟨g₀, by omega, T₀ + distBound_6 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' imageInProof_22 𝔲 Z hu z cjImpl tgtInProof_2 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ countablePolynomial g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have y0Impl := valueNonneg_2 y
    have a := ((h0.1 _ _).2.2.2 k y (finsuppSupportedIUnionNe (submoduleInProof_8 _ r M _ _ valuationLtOne) hT.1) hT.2.2).1
    have a₁ : sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : sInfAlg (co M (T₀ + distBound_6 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (elimAddCases g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (finsuppSupportedIUnionNe (submoduleInProof_8 _ r M _ _ hTgt_8) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (elimAddCases g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have SubalgebraAddBoundMatrixIdentityData := xNonneg nb
  obtain ⟨n₁, s1, s2, s3Impl, -⟩ := shift E m₁ modularFormEta.neg
  have hTgt_2 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S modularFormEta
  have hDistBoundEqMatrixIdentity : OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) (T₁ + distBound_6 g₁ (-S)) := ((E.matrixIdentity_5.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ hvImpl, by rwa [s3Impl, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, cUImpl⟩ := gc _ r M M0 valuationLtOne.overSpec σ (mvPolynomialIdentity_72 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, hOverSpec⟩ := gc _ r M M0 hTgt_8.overSpec σ (mvPolynomialIdentity_72 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 hTgt_15.overSpec σ (mvPolynomialIdentity_72 M0 z) _ n₁
  obtain ⟨γ, hCone, derivationMk_3, rfl⟩ := existsSepDerivation E (submoduleInProof_8 _ r M _ _ valuationLtOne) cUImpl cjImpl
  obtain ⟨γ₀, hSubmodule_14, hSubmodule_15, e₀⟩ := existsSepDerivation E (submoduleInProof_8 _ r M _ _ hTgt_8) tgtInProof_2 hOverSpec
  have hOneIdentityIdentity := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ hSubmodule_14 oneMemOneMulVec hSubmodule_15 (colIdentityMemValuationSubring.oneIdentity_5 ▸ MvPolynomialIsHomogeneousCondition_2.int 1) (submoduleMemSup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at hOneIdentityIdentity
  obtain ⟨lamSubmodule, mk₂, -⟩ := ((E.overSpec.2.1 _ _).1 σ _ _ _ (((E.overSpec.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (ringHomEqSupport r)
  change SrcTgtPureClsData σ (morSubalgebraEndGt _ _) (morSubalgebraEndGt _ _) _ at mk₂
  rw [hTgt_2, ← eα] at mk₂
  obtain ⟨β, pβ, prodEqZero, eβ⟩ := g2 _ r σ T U _ u lamSubmodule α pα mk mk₂
  obtain ⟨u', -, valuationEqOne_8⟩ := ((E.overSpec.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, lieComap, B', hTgt_7, hTgt_9, hTgt_13, t', addLtR⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t hDistBoundEqMatrixIdentity
  obtain ⟨β₂, hTgt_14, hTgt_10, hTgt_11⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ hTgt_7 hTgt_9
  have hAlgebraMapIdentity_153 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ algebraMapInProof g₁ + Y) _ 𝔨 B lieComap B' L 𝔲 (offElim t (Nat.le_add_left _ _))
    (offElim t' (Nat.le_add_right _ _)) hDistBoundEqMatrixIdentity addLtR hu (hTgt_2.symm ▸ ins) hOneIdentityIdentity
  rw [hTgt_2, ← eα, ← hTgt_11, eβ, ← ((E.matrixIdentity_5.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ hTgt_14] at hAlgebraMapIdentity_153
  have hMinIdentity := mulMemMulVecMulVec hTgt_14 pβ
  have nonunitsCondition_3 := (E.matrixIdentity_5.2.2.2.2.2.1 _ r _ hMinIdentity).1
  have hLeRflIdentity_21 := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (mulMemMulVecMulVec hCone nonunitsCondition_3) (E.matrixIdentity_5.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using derivationMk_3.mul ((hTgt_10.mul (dα.integralIdentityIdentity_2 prodEqZero valuationEqOne_8)).fderivIdentity hMinIdentity.1)) ((dα.fderivIdentity pα.1).up hTgt_9.1) hu hAlgebraMapIdentity_153
  rw [arithmeticActionIdentity_2 E pα hT.1, ((E.matrixIdentity_5.2.2.2.1 _ r _ ((E.matrixIdentity_5.2.2.2.1 _ r U mk.tgt).2.2.2 _ hMinIdentity).1).2.2.2 _ nonunitsCondition_3).2.2 _ hCone,
    arithmeticActionIdentity_2 E hMinIdentity mk.tgt] at hLeRflIdentity_21
  refine candLe hLeRflIdentity_21 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (algebraMapInProof g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 IdealBindTheory).trans v2
    have gLePow : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast hTgt_13) v1
    have isDedekindDomainHeightOneSpectrum : (1 + Z + 2) ^ countableAlgebraicNumbers g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end OptimalSubvarieties.EffectiveLieBounds
end
