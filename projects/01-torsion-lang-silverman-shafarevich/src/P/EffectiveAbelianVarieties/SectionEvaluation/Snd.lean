import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.Ext
import P.EffectiveAbelianVarieties.SectionEvaluation.DenseRangeDenseRangeCast
import P.EffectiveAbelianVarieties.ThetaValueHeights.TermPosDef
import P.EffectiveAbelianVarieties.ComplexUniformization.AddSubgroupTor
set_option autoImplicit false

open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix CanonicalHeights.P.DifferentiableCompSymmTheory in
open Arithmetic.AbelianHeights.RelativeForm (ArithmeticAbelianHeightsCondition_4) in
open ExplicitAbelianVarieties.RelativeFormImpl (valuationIdentity_24) in
theorem CanonicalHeights.P.snd (canonicalHeights_5 : CanonicalHeights.AddSubgroupMatrixCondition_4) (canonicalHeights_16 : CanonicalHeights.SubringSubmoduleCondition_4) (mulEqDiagonal_2 : CanonicalHeights.MatrixDimCondition) (distIdentity_6 : CanonicalHeights.IsAlgClosedCharZeroCondition_4) : CanonicalHeights.InlIdentityUnivCondition := by
  intro K _ A m c s
  have toSubringMembership := s.minpolyIdentity.sg
  have hEmbIdentity := s.emb.tr.sg
  obtain ⟨Λ, hΛ, idealInProof_2⟩ := addSubgroupIff_3 toSubringMembership
  obtain ⟨P, hP⟩ := toSubringMembership.algebraMapEqAeval
  obtain ⟨P₀, hP₀⟩ := AlgebraicIndependentIntermediate.natDegreeNeEval_2 hEmbIdentity
  have on : ∀ z, ∃ b, mapsToIdentity s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, mapsToIdentity s.W (a + b) = mapsToIdentity s.W a + mapsToIdentity s.W b := hP ▸ map_add P
  have constantCoeffEqAdd : ∀ a b, mapsToIdentity s.W (a - b) = mapsToIdentity s.W a - mapsToIdentity s.W b := hP ▸ map_sub P
  have submoduleInProof_2 : ∀ a b : ZmultiplesCarrier (Fin (8 * A.dim)), existsEncArr (a - b) = existsEncArr a - existsEncArr b := map_sub (AlgebraicIndependentIntermediate.pderivGt _)
  have hD : Dense (Set.range fun a => mapsToIdentity s.W (existsEncArr a)) := hP ▸ P.surjective.denseRange.comp (IsTopologicalAddGroupDenseRangeTheory.den _) P.continuous
  obtain ⟨maxNonnegative, Θ, hTotalDegreeEqBy_2, hMaxNonnegativeCanonicalHeights, hFinitePlaceIdentity_8, hΘ⟩ := resultantIffRoots canonicalHeights_5 c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := mulEqDiagonal_2 K A m c s
  obtain ⟨a, sh⟩ := s.mvPolynomialDvdAeval
  obtain ⟨χ, hχ, hToLinearMapToAddMonoidHom⟩ := gramEqDet (P₀.toLinearMap.toAddMonoidHom.comp (AlgebraicIndependentIntermediate.pderivGt _).toAddMonoidHom) (fun b => mapsToIdentity s.W (existsEncArr b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, x2Impl⟩ := DifferentiableCompSymmTheory.ext toSubringMembership hEmbIdentity (f := χ) (hToLinearMapToAddMonoidHom.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', y1Impl, y2⟩ := DifferentiableCompSymmTheory.ext hEmbIdentity toSubringMembership (h1 4).1.1
  have idealQuotient : ∀ v, X (Y v) = v := AlgebraicIndependentIntermediate.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.gEqInl (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [DifferentiableCompSymmTheory.ackMembership] at e
    show X (Y (existsEncArr v)) = existsEncArr v
    rw [y1Impl, x1, ← e, hχ]
    simp only [hb]
    rw [castAddEqV]
  have jx : ∀ b, s.j (X (existsEncArr b)) = AllData.Pt.map (avImpl A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.analyticAtGtPolynomial]
  have cardBound_4 : ∀ b ∈ addSubgroupInProof _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := AlgebraicIndependentIntermediate.uniformPoints_19 o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (AlgebraicIndependentIntermediate.isHomogeneousMemAlgebraMap.1 o) 0).2, map_zero]
  have grpOverEqSpan : ∀ v, s.j v = 0 → Y v ∈ addSubgroupInProof _ := fun v o => by
    obtain ⟨b, rfl⟩ := AlgebraicIndependentIntermediate.uniformPoints_19 (s.emb.tr.ker.1 o)
    rw [y1Impl]
    exact AlgebraicIndependentIntermediate.isHomogeneousMemAlgebraMap.2 ((h1 4).1.2 b (AllData.injectiveInProof_3 (avImpl A) s.e rfl ((s.analyticAtGtPolynomial b).trans (o.trans (map_zero _).symm))))
  choose natDegreeEqQ hl using maxNonnegative
  refine ⟨X, fun a => Y (natDegreeEqQ a), fun a => (congrArg s.j (idealQuotient _)).trans (hl a), fun v => ⟨Y v, idealQuotient v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := finrankBound s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', mvPowerSeries_3 σ (ThetaCharacteristics.K.inlIdentity 4 s.W b) (ThetaCharacteristics.K.inlIdentity 4 s.W b') ↔ mvPowerSeries_3 σ (periodPair 4 s.W (mapsToIdentity s.W b)) (periodPair 4 s.W (mapsToIdentity s.W b')) := fun b b' => by
    rw [toSubringMembership.inlIdentityEqPow, toSubringMembership.inlIdentityEqPow]
    exact iffInvSmulSmulToPIdentity (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : valuationIdentity_24 s.W = ThetaCharacteristics.K.inlIdentity 4 s.W := funext fun b => funext fun i => ExplicitAbelianVarieties.belowEqIsLeft toSubringMembership.1 4 _ i
  have v2 : ∀ b b', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b' ↔ mvPowerSeries_3 σ (periodPair 4 s.W (mapsToIdentity s.W b)) (periodPair 4 s.W (mapsToIdentity s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', IdealIndRenameBindData (subIffIdeal 4 s.ε s.θ b') (γ ∘ subIffIdeal 4 s.ε s.θ b) → mvPowerSeries_3 σ (periodPair 4 s.W (mapsToIdentity s.W (existsEncArr b))) (periodPair 4 s.W (mapsToIdentity s.W (existsEncArr b'))) := fun b b' o => by
    have e : ∀ b, ThetaCharacteristics.K.inlIdentity 4 s.W (existsEncArr b) = s.κ • (s.e ∘ subIffIdeal 4 s.ε s.θ b) := fun b => funext (ThetaConstants.lab_2.inlIdentityEqMul s.minpolyIdentity b)
    have padicAlgCl_21 : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((inlIdentity_11 toSubringMembership).ne _))
    rw [← v1, e, e, iffInvSmulSmulToPIdentity padicAlgCl_21 padicAlgCl_21]
    exact vanishingIdealIff hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : ZmultiplesCarrier (Fin (8 * A.dim)) →ₗ[ℚ] ZmultiplesCarrier (Fin (8 * A.dim)), ∀ b, n • b ∈ submoduleInProof_19 _ →
      mvPowerSeries_3 σ (periodPair 4 s.W (mapsToIdentity s.W (existsEncArr b))) (periodPair 4 s.W (mapsToIdentity s.W (existsEncArr (U b)))) ∧ CanonicalHeights.overSpec s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((canonicalHeights_16 _ _ _ _ _ _ s.minpolyIdentity s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 primrecGtUnpair o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact comapAlgebraMap_2 s.π (AddMonoidHom.mk' (fun P : MatrixMvPolynomialMatrixZeroLocus A => CanonicalHeights.overSpec s.le γ • P) (smul_add _)) (a 0) (wittVector b o _) fun j => wittVector b o _
  have g1 : TwoFamGenSymData Λ fun z => Θ (N *ᵥ z) := ⟨hTotalDegreeEqBy_2.comp (aevalIdentity_100 N), fun _ => hMaxNonnegativeCanonicalHeights _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← x2Impl, ← x2Impl]
    exact hFinitePlaceIdentity_8 _ _ (by rw [map_add, map_add, cardBound_4 l ((hΛ l).1 o), add_zero])⟩
  have g2 : TwoFamGenSymData Λ fun z => periodPair 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨idealInProof_2.diff.comp ((aevalIdentity_100 N').comp (aevalIdentity_100 N)), fun _ => idealInProof_2.ne _, fun z l o => (idealInProof_2.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← x2Impl, ← y2]
    exact (hΛ _).2 (grpOverEqSpan _ (cardBound_4 l ((hΛ l).1 o))))⟩
  have k1Impl := centerInvariant (σ := σ) (jointProjectiveImageZariskiClosed idealInProof_2) idealInProof_2.diff idealInProof_2.ne idealInProof_2.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show mvPowerSeries_3 σ (Θ (N *ᵥ mapsToIdentity s.W (existsEncArr b))) (Θ (N *ᵥ mapsToIdentity s.W (existsEncArr (U b))))
    rw [← x2Impl, ← x2Impl, hΘ σ k, jx, jx, specCommRingCatEq (avImpl A) k (CanonicalHeights.overSpec s.le γ) hγ, (hU b o).2])
  have k2Impl := centerInvariant (σ := σ) (jointProjectiveImageZariskiClosed idealInProof_2) idealInProof_2.diff idealInProof_2.ne idealInProof_2.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show mvPowerSeries_3 σ (periodPair 4 s.W (N' *ᵥ (N *ᵥ mapsToIdentity s.W (existsEncArr b)))) (periodPair 4 s.W (N' *ᵥ (N *ᵥ mapsToIdentity s.W (existsEncArr (U b)))))
    rw [← x2Impl, ← x2Impl, ← y2, ← y2, x1, x1, y1Impl, y1Impl]
    exact v3 _ _ (distIdentity_6 K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (k1Impl (mapsToIdentity s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have c3Impl : ∀ b b', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b' → cjImpl (avImpl A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, x2Impl, x2Impl]
    exact (k1Impl _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, c3Impl b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, constantCoeffEqAdd, constantCoeffEqAdd]
    refine DifferentiableCompSymmTheory.intermediateFieldGt (jointProjectiveImageZariskiClosed idealInProof_2) idealInProof_2.diff idealInProof_2.ne idealInProof_2.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    obtain ⟨n', hValueNeZero_40, o'⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 hValueNeZero_40)
    have w : (n * n') • b ∈ submoduleInProof_19 _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ submoduleInProof_19 _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, submoduleInProof_2, submoduleInProof_2, constantCoeffEqAdd, constantCoeffEqAdd] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (natDegreeEqQ p))
    have e0 := c3Impl _ _ q
    rw [idealQuotient] at e0
    have e := (congrArg (cjImpl (avImpl A) k) (hl p)).symm.trans e0
    have r : mvPowerSeries_3 σ (periodPair 4 s.W (N' *ᵥ (N *ᵥ mapsToIdentity s.W (Y (natDegreeEqQ p))))) (periodPair 4 s.W (N' *ᵥ (N *ᵥ mapsToIdentity s.W b'))) := (k2Impl _).2 _ ((v2 _ _).1 q)
    rw [← x2Impl, ← x2Impl, idealQuotient, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((idealInProof_2.inj _ _).2 ?_))
    show mapsToIdentity s.W (Y (X b')) - mapsToIdentity s.W (Y (natDegreeEqQ p')) ∈ Λ
    rw [← constantCoeffEqAdd, hΛ, ← map_sub]
    exact grpOverEqSpan _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
