import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition
import P.SiegelModularVarieties.AnalyticDiscs.PolynomialCondition
import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleSystem
import P.SiegelModularVarieties.ProductLieSubalgebras.GLin
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G
theorem onePosFactorialBound (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (liftExistsNatGe : MumfordTateBounds.ContainsSpecialLinearLieCondition_3) (t3Impl : GaloisOrbitLemmas.ContainsSpecialLinearLieCondition_6) (baseSuppIdentity : GaloisOrbitLemmas.ContainsSpecialLinearSubmodule_9)
    (gramCard : GaloisOrbitLemmas.ContainsSpecialLinearFamCondition_2) : ContainsSpecialLinearSubring := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := liftExistsNatGe g 1 one_pos R₀ hF₀.factorialBound hF₀.submatrixIdentity (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.factorialBound))
  obtain ⟨C, k₂, hC, hT⟩ := t3Impl g R₀ hF₀.factorialBound hF₀.submatrixIdentity
  obtain ⟨cF, k₃, hF⟩ := baseSuppIdentity g R₀ hF₀.factorialBound hF₀.submatrixIdentity
  obtain ⟨c₂, k₄, h₂⟩ := gramCard g R₀ hF₀.factorialBound hF₀.submatrixIdentity
  obtain ⟨e, hCBound_3, he⟩ := SiegelOptimalBounds.powBoundInProof_26 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 13) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 13) k₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 13) k₃)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 13) k₄)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hF₀.factorialBound ?_)
    rw [hCBound_3]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hCBound_3 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS hspImpl hq h0 hm hb hact valuationBound_4 hε hsmImpl
  have inlEqMvPolynomial : ∀ τ, SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ → SiegelModularVarieties.SubSubmoduleCondition 𝔥 τ := fun τ h => ((dimInProof_5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (inlEqMvPolynomial _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (hspImpl hx)
  obtain ⟨v, hvImpl⟩ := ((addBound_3 g 𝔥 _ (inlEqMvPolynomial _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have b3Impl : Bd (B ^ (e + 1)) v := by
    refine xLePow ((hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at hsmImpl
  generalize B ^ (e + 1) = X at x1 b3Impl hsmImpl
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, castAddCard_2⟩ := hF (GaloisOrbitLemmas.spanInsert v)
  have hw : ∀ T ∈ detEqUniv g r, SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T) ∈ submoduleInProof_11 g ∧ castAddNatAdd (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) = ofRealIdentity (rankLeMinpoly T) := fun T hT => by
    have e1 := (j2Impl g).1 (rankLeMinpoly T) hT.2
    exact ⟨by change sym _ ∈ pNeEval g; rw [e1]; exact hT.2, congrArg ofRealIdentity e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨xLePow (hS γ hγ).1 x1, xLePow (hS γ hγ).2 x1⟩) b3Impl _ hm (xLePow hb.2.2.1 x1)
    (hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).1 (le_trans (le_of_eq (by ring)) hsmImpl) fun γ ⟨L, w1Impl, w2Impl⟩ => by
      obtain ⟨b1Impl, b2Impl⟩ := valuationBound_4 γ ⟨L, w1Impl.trans (by nlinarith), w2Impl⟩
      rw [← hact, ← (hw _ b1Impl.1).2]
      refine ((castAddCard_2 _ (hw _ b1Impl.1).1).2 X _ hX (by rw [(hw _ b1Impl.1).2]; exact xLePow b1Impl.2.2.1 x1)).2 fun p q => ?_
      refine b2Impl (fun T => Φ (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((castAddCard_2 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact xLePow hT.2.2.1 x1)).1
          (iffCast.2 b3Impl) p q) fun T h => ?_
      rw [(castAddCard_2 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (inlEqMvPolynomial _ (hq T h)) hvImpl).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (dimInProof_5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((logLeMul g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).2.2.2.1 _ (key τ hτ))⟩)
end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G
theorem factorialBoundCardSum (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (adm : SubringSubalgebraCondition_7) (logLeFinrank : BinaryPolynomialTopCondition_2) (singleSubmoduleIdentity : SubringLieCondition_4) : ContainsSpecialLinearSubmodule_4 := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := singleSubmoduleIdentity g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := logLeFinrank (idealMvPowerSeries_2 g) (Fin r) R₀ hF₀.factorialBound (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := logLeFinrank (Fin r) (Fin r) R₀ hF₀.factorialBound (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := SiegelOptimalBounds.powBoundInProof_26 (Fintype.card (idealMvPowerSeries_2 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 11) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 11) k₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 11) k₃)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 11 hF₀.submatrixIdentity)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 11 hF₀.r)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 11) hF₀.factorialBound ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, hNatDegreeBound, hs₀, hvImpl, hs, ht, hj, -, sU, linearMapFstAdd⟩ h0 hγ ⟨⟨hT₁, -, rangeInProof_5, -⟩, valuationBound_4⟩ hA hcomm hε hsmImpl
  obtain ⟨P, p1, p2, p3Impl⟩ := h₁ 𝔥 U _ B hB hA rangeInProof_5 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have n2Impl : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have x2Impl := up e₁ (by omega)
  have powBoundInProof_2 := (n2Impl e₂).trans (up _ (by omega))
  have powBoundInProof_8 := (n2Impl e₃).trans (up _ (by omega))
  have valuePos_6 := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at hsmImpl
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at valuePos_6
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 hsmImpl
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (idealMvPowerSeries_2 g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) valuePos_6
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) valuePos_6
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast hNatDegreeBound) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((powBoundInProof_238 hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (algebraMapIdentity_5 q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : MvPowerSeriesMonomialCondition B T) => hcoordEach_8 hX hg hr (P := fun j k => idealEqFinrank (P j k)) (T := T)
    (fun j k a b => by
      have : ‖idealEqFinrank (P j k) a b‖ = ‖P j k a b‖ := by simp [idealEqFinrank, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((p3Impl j k).1 a b).trans x2Impl)
    (divEqInvMulNormDiv hq hvImpl (hN.trans x1)) (divEqInvMulNormDiv hq hs (hN.trans x1)) (xLePow hT.2.1 (by rwa [pow_one]))
  have hem := hcoordEach_9 (fun j k => idealEqFinrank (P j k)) (idealEqFinrank (algebraMapIdentity_5 q v₀)) (idealEqFinrank (algebraMapIdentity_5 q s₀))
  have hI : subalgebraInProof ((q : ℚ) • algebraMapIdentity_5 q v₀) := by
    rw [algebraMapIdentity_5, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact subalgebraInProof.map v₀
  generalize algebraMapIdentity_5 q v₀ = b₀ at ad hfb hem hI
  generalize algebraMapIdentity_5 q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ detEqUniv g r) (h : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T)) =>
    aMemIntermediateField l1 maxLeMaxRightMap hT P (fun j k => mulIdentity_32 (p3Impl j k).2 h.2.2) (idealEqFinrank b₀) (idealEqFinrank c₀)
  have aMembership : ∀ x, subringInProof_161 (fun j k => idealEqFinrank (P j k)) (idealEqFinrank x) = idealEqFinrank (matrixInProof_44 P x) := fun x => (matrixIdentity_157 (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ submoduleMatrix_6 ℂ U, subringInProof_161 (fun j k => idealEqFinrank (P j k)) y = y := fun y hy => sub_eq_zero.1
    (vMembership_3 (subringInProof_161 (fun j k => idealEqFinrank (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((aMembership x).trans (congrArg idealEqFinrank (p2 x hx)))) y hy)
  have finrankBound_4 : ∀ y, subringInProof_161 (fun j k => idealEqFinrank (P j k)) y ∈ submoduleMatrix_6 ℂ U := fun y =>
    vMembership_3 _ _ (fun x _ => (aMembership x).symm ▸ submoduleMatrixMembership ℂ (p1 x)) y (yMemSubmoduleMatrix_2 y)
  have comapIffValuation : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, matrixInProof_12 (v - matrixInProof_4 b₀) = matrixInProof_12 v - idealEqFinrank b₀ := fun v => by rw [matrixIdentity_98, matrixCast_2]
  have cS : ∀ (c : subalgebraInProof_3 r ℚ) (b : OptimalSubvarieties.subringInProof_9 g r ℚ) (v : OptimalSubvarieties.subringInProof_9 g r ℝ),
      matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v) = idealEqFinrank c + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b) (matrixInProof_12 v) := fun c b v => by
    rw [addGt_13, matrixIdentity_155, matrixCast_2, ← matrixCast_2 b, show matrixInProof_12 (bkImpl (matrixInProof_4 b) v) = bkImpl (matrixInProof_12 (matrixInProof_4 b)) (matrixInProof_12 v) from matrixMapSubEq ofRealHom _ _]
    push_cast
    rfl
  have uniformBounds_57 : ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → hcoordEach (fun j k => idealEqFinrank (P j k)) (idealEqFinrank b₀) T = 0 ∧
      NumberFieldLamCondition (fun j k => idealEqFinrank (P j k)) (idealEqFinrank b₀) (idealEqFinrank c₀) T ∈ submoduleMatrix_6 ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have a4Impl := matrixMemSubmoduleMatrix_4 a2
    rw [comapIffValuation] at a4Impl
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ a4Impl)
    exact ⟨by rw [g1, fix _ a4Impl, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix_2 ht.2.2.2 a4Impl (finrankBound_4 f)))⟩
  obtain ⟨hPQ, γ₀, b, c, linkInProof_2, eγ⟩ := (prodEqMul g r).2.2.1 γ hγ
  have hspImpl := ((l2Impl g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have e3Impl := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at e3Impl
    rwa [e3Impl]
  have hb := subalgebraInProof.map b
  have hCIdentity_3 := subalgebraInProof.map c
  have hSubalgebraIdentity_14 : subalgebraInProof (derivationInProof γ₀.1) := subalgebraInProof.map γ₀.1
  rw [← linkInProof_2] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ hCIdentity_3 hcs
  generalize derivationInProof γ₀.1 = γ₁ at eγ hspImpl hSubalgebraIdentity_14 hcomm
  obtain ⟨z0, logDetEqMax, -⟩ := (maxLeMaxRightMap g r).1 T₀ h0.1
  have e1 := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T₀) h0.1.2 (morGt T₀) _ logDetEqMax).2.2.2.2 γ₁ hspImpl b₁ _ hcs
  rw [z0, ← eγ, ← (l2Impl (g + r)).1] at e1
  have hsy : (ssImpl T₀ + matrixInProof_12 (matrixInProof_4 ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b₁) (toR γ₁ * morGt T₀))).IsSymm := by
    refine logDetEqMax.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, mvPolynomialSubring, -⟩ := (maxLeMaxRightMap g r).2.1 _ (((l2Impl g).2.2.2 γ₁ hspImpl).2 (rankLeMinpoly T₀) h0.1.2).1 (toR γ₁ * morGt T₀ + matrixInProof_4 b₁) _ hsy
  rw [← e1] at ev mvPolynomialSubring
  generalize arithmeticActionImpl γ.1 T₀ = T₁ at ev mvPolynomialSubring hT₁ rangeInProof_5 valuationBound_4 hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀) ∈ submoduleMatrix_6 ℝ U := by
    refine vMembership_3 ⟨⟨fun y => matrixInProof_4 γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = matrixInProof_44 P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [matrixInProof_44, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (p3Impl _ _).2]
    change matrixInProof_4 γ₁ * matrixInProof_4 x ∈ _
    rw [← mulIdentity_4, this]
    exact submoduleMatrixMembership ℝ (p1 _)
  have hv1 : morGt T₁ - matrixInProof_4 b₀ = matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀) + matrixInProof_4 (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, matrixIdentity_172, matrixIdentity_101, mulIdentity_4, Matrix.mul_sub]
    change matrixInProof_4 γ₁ * morGt T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, hLogNonnegIdentity, hOutIdentity, hAbsLeIdentity_2⟩ := (h₂ N).2 U _ sU hn
    have d := oneLeMatrix l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((hSubalgebraIdentity_14.mul hI).add (hb.smul q)).intermediateFieldGt hI) hOutIdentity
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← comapIffValuation, hv1, addGt_13, map_add, fix _ (matrixMemSubmoduleMatrix_4 hu), matrixCast_2, aMembership, add_sub_add_left_eq_sub, ← subIdentity_18, ← matrixCast_2] at g1
    have s1 := matrixInProof_501 maxLeMaxRightMap (τ := rankLeMinpoly T₁) hT₁.2 (matrixInProof_4 (b' - matrixInProof_44 P b')) hX hg' (by positivity) (xLePow rangeInProof_5 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ valuationBound_4 _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(uniformBounds_57 T hT).1]; rfl
    have s2 := matrixLePow_18 hX (by positivity) hg hr (xLePow hLogNonnegIdentity powBoundInProof_2) s1
    rw [matrixCast_2, subIdentity_18, map_sub, matrixIdentity_414 l (matrixInProof_44 P b'), hAbsLeIdentity_2 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have hv2Impl : morGt T₁ - matrixInProof_4 b₀ ∈ submoduleMatrix_6 ℝ U := hv1 ▸ add_mem hu (submoduleMatrixMembership ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, hv2Impl, ?_⟩
  have a4Impl := matrixMemSubmoduleMatrix_4 hv2Impl
  have ackBound_2 := matrixMemSubmoduleMatrix_2 ht.2.2.2 (p := idealEqFinrank (γ₁ * b₀ + b₁ - b₀)) (submoduleMatrixMembership ℂ hb') (matrixMemSubmoduleMatrix_4 hu)
  rw [comapIffValuation] at a4Impl
  obtain ⟨f, hf⟩ := g2 (fix _ a4Impl)
  rw [cS] at a3 mvPolynomialSubring ⊢
  have hJImpl : (idealEqFinrank γ₁)ᵀ * J (Fin g) ℂ * idealEqFinrank γ₁ = J (Fin g) ℂ := by
    have := congrArg idealEqFinrank (SymplecticGroup.mem_iff'.1 hspImpl)
    rwa [castEqMatrix, castEqMatrix, show idealEqFinrank (J (Fin g) ℚ) = J (Fin g) ℂ from castInProof_5 (Rat.castHom ℂ)] at this
  have rNeEval : ∀ p p' : OptimalSubvarieties.subringInProof_9 g r ℚ, idealEqFinrank (subringSubalgebra ℚ p p') = subringSubalgebra ℂ (idealEqFinrank p) (idealEqFinrank p') := matrixMapSubEq (Rat.castHom ℂ)
  have key : ssImpl T₁ - (idealEqFinrank c₀ + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b₀) (matrixInProof_12 (morGt T₁))) =
      ssImpl T₀ - (idealEqFinrank c₀ + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b₀) (matrixInProof_12 (morGt T₀))) +
      (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank (γ₁ * b₀ + b₁ - b₀)) (matrixInProof_12 (matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀))) +
      idealEqFinrank ((2 : ℚ)⁻¹ • (c₁ + subringSubalgebra ℚ b₁ (γ₁ * b₀) - subringSubalgebra ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [mvPolynomialSubring, ev, show toR γ₁ = matrixInProof_4 γ₁ from rfl]
    simp only [addGt_13, matrixIdentity_25, matrixIdentity_98, matrixCast_2, addIdentity_227, subIdentity_18, castEqMatrix, matrixSubIdentityEq, rNeEval, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, mulIdentity_177 hJImpl, valueEqZero_72, Rat.cast_inv, Rat.cast_ofNat]
    module
  have ackBound_3 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ ackBound_2)
  rw [key] at hf ⊢
  refine add_mem ackBound_3 (submoduleMatrixMembership ℂ ?_)
  by_contra hn
  obtain ⟨l, hLogNonnegIdentity, hOutIdentity, hAbsLeIdentity_2⟩ := (h₃ N).2 L _ linearMapFstAdd hn
  have d := oneLeMatrix l _ (2 * (q * q)) (by positivity) (by
    have := (((hCIdentity_3.smul q).smul q).add ((subalgebraSubringSubalgebra hb (hSubalgebraIdentity_14.mul hI)).smul q)).intermediateFieldGt (subalgebraSubringSubalgebra hI ((hSubalgebraIdentity_14.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) hOutIdentity
  have s2 := valuationBound_4 _ (X ^ 3 * X ^ 14) (hem.2.degreeOfEqMinpoly l)
    (fun T hT => matrixLePow_18 hX (by positivity) hr hr (xLePow hLogNonnegIdentity powBoundInProof_8) (hfb T hT).2) fun T hT => matrixEqZero_65 hAbsLeIdentity_2 _ (uniformBounds_57 T hT).2
  rw [hf, map_sub, map_add, matrixEqZero_65 hAbsLeIdentity_2 _ ackBound_3, matrixEqZero_65 hAbsLeIdentity_2 _ (Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix_2 ht.2.2.2 a4Impl (finrankBound_4 f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr
end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G
theorem logPos_47 (c₀ p R₀ : ℕ) (hR₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ SiegelOptimalBounds.E 1 R₀ ∧ c ≤ SiegelOptimalBounds.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := GaloisOrbitLemmas.mEqPow (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have hMaxBound_2 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun Y Z R hY algebraMapInProof_154 b3Impl => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le b3Impl
  set E := Real.exp Z with hEImpl
  have hZE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hE1 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 algebraMapInProof_154
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hJImpl
  have q1Impl : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have J0Impl : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hAevalGtElim : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 J0Impl
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have q2Impl : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have NumberFieldIsCMCondition : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hE1
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hAevalGtElim, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul q2Impl NumberFieldIsCMCondition (Nat.cast_nonneg _) (by positivity)
  have a4Impl : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 J0Impl, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, a4Impl.trans ?_, a4Impl.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul b3Impl hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hAevalGtElim, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ hE1 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (hMaxBound_2.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem morGtMemSubmoduleMatrix (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : ContainsSpecialLinearLieCondition_8) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : subringInProof_4 (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.factorialBound hF₀.submatrixIdentity hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, lieInProof_138, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4, hGcdDvdRightIdentity⟩ := he 𝔩 T N h1 h2 h4
  have hα : mapMatrixIdentity_2 (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)) := (((prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have hMulNonnegIdentity_13 : SiegelModularVarieties.numberFieldHeight (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)) lieInProof_138 𝔩 := ackBound_3
  have b1Impl := (((modelInProof_3 g r _ (modelInProof_3 g r _ hα).1).2.2.2 𝔩 lieInProof_138 fun A => by
    rw [hMulNonnegIdentity_13, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨b2Impl, -, b3Impl, -⟩ := (lieInProof_5 g r T h1.1).2.2.1 lieInProof_138 b1Impl.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast a4Impl i j, fun i j => by exact_mod_cast ackBound_2 i j, b2Impl,
    b3Impl (ackBound_5 h3) ▸ hMulNonnegIdentity_13, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4, hGcdDvdRightIdentity⟩
theorem redFactorialBound (red : ContainsSpecialLinearArithmetic) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (ha2Impl : GaloisOrbitLemmas.BallEqvCondition) (valuationEqOne_5 : GaloisOrbitLemmas.AevalIdentityArithmeticAction) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition)
    (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : ContainsSpecialLinearLieCondition_8) (subSubmodule : SubmoduleSubmoduleLieCondition_2) (logHeightBound : SubringLamCondition_3) (normLeC : SubringBaseVarCondition) (linearMapMulRight : SubringLieCondition_6) (logLeFinrank : BinaryPolynomialTopCondition_2) : SubringLamCondition_5 := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, hred⟩ := red g R₀ hF₀.factorialBound hF₀.submatrixIdentity
  obtain ⟨_, -, hE⟩ := valuationEqOne_5 (g + r)
  obtain ⟨cBImpl, k₂, hB⟩ := logHeightBound g r R₀ hF₀
  obtain ⟨eRImpl, k₃, hR⟩ := normLeC g r c hc _ (hF₀.up 1) k₁
  obtain ⟨mulBoundInProof_3, k₄, hM⟩ := morGtMemSubmoduleMatrix prodEqMul modelInProof_3 lieInProof_5 ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, hCBound_3, s1, s2⟩ := linearMapMulRight g r R₀ hF₀
  obtain ⟨eCImpl, hJumpEqJumpLift, hC⟩ := logLeFinrank (idealMvPowerSeries_2 (g + r)) (idealMvPowerSeries_2 (g + r)) R₀ hF₀.factorialBound (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, ha1Impl⟩ : ∃ a, a = 2 * (cBImpl + 1) * eRImpl + 2 * mulBoundInProof_3 := ⟨_, rfl⟩
  obtain ⟨a3, ha3Impl⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have hJumpEqJumpLift_3 : a3 ≤ SiegelOptimalBounds.E 27 R₀ := (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) k₂)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) (EEImpl k₃))
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) (EEImpl k₄))
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) hCBound_3)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 26) hF₀.factorialBound ?_)
    rw [ha3Impl, ha1Impl]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  obtain ⟨m, c1, hDerivative_5, hLogPosFactorialBound, hp⟩ := logPos_47 c₀ ((a3 + 2) * eCImpl) (SiegelOptimalBounds.E 27 R₀) (hF₀.factorialBound.E 27) (SiegelOptimalBounds.cardLeMinpoly 27 k₀) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) k₂)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) (EEImpl k₃))
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) (EEImpl k₄))
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) hCBound_3)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 26) hJumpEqJumpLift)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 26) hF₀.factorialBound ?_)
    rw [ha3Impl, ha1Impl]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  obtain ⟨c2, k', h2⟩ := SiegelOptimalBounds.powBoundInProof_26 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 28) hJumpEqJumpLift_3)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 28) (EEImpl hDerivative_5))
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 28) (EEImpl hLogPosFactorialBound))
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 28) hF₀.factorialBound ?_)
    rw [k']
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb algebraMapInProof_154 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hCBound_3 hJumpEqJumpLift hJumpEqJumpLift_3 hDerivative_5 hLogPosFactorialBound k' hF₀
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := D.base
  have hY := D.two
  have hZ1 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, q1Impl, ht, q2Impl, q3Impl, q4Impl⟩ := hp Y Z a.R hY algebraMapInProof_154 b3Impl
  have hZE := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have x2Impl : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hZ1 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at q3Impl q4Impl x1 x2Impl
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 algebraMapInProof_154).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := powBoundInProof_238 hX k
    have h3 := powBoundInProof_238 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have le2Impl : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨submoduleMatrix, n1, n2Impl⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (powBoundInProof_238 hX a1))⟩
  have toNNRealSubmodule := st _ _ (e + 1) (st submoduleMatrix _ (e + 1) n2Impl)
  rw [← ha3Impl] at toNNRealSubmodule
  have powBoundInProof_3 := (le2Impl submoduleMatrix).1
  have addLePow := (le2Impl ((submoduleMatrix + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [b2Impl, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, tLeNatAbs lam (a.β (j / Q)) ∈ 𝒯 ∧
      SubmoduleSpanCondition (closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q))))).toSubmodule (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : submoduleAddSubmonoid (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ TotalDegreeCondition (closedBallMembership ⊥ (tLeNatAbs lam (a.β (j / Q)))) N ∧ baseVarInProof γ ∧ Bd submoduleMatrix γ.1 ∧
        Bd submoduleMatrix γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData submoduleMatrix q v₀ s₀ 𝔥 U L (closedBallMembership ⊥ (arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hR0Impl := b1Impl.1
    obtain ⟨m1, N, complexInProof_20, hPowEqLeMulOfPosRight_3⟩ := D.evalMemMul j Q q0 (hj.le.trans q1Impl) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := submoduleSubalgebraSubring j2Impl hValuationSubringGtPowerSeries b1Impl δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (submoduleInProof_13 δ (a.β a.c)))
      (sym (submoduleInProof_13 δ (a.β (j / Q)))) := ha2Impl _ _ ok _ hball
    have finsuppStrictBound : sym (submoduleInProof_13 δ (a.β a.c)) ∈ pNeEval _ := ok.2.2 (mem_ball_self hR0Impl)
    have w1Impl : submoduleInProof_13 δ (a.β (j / Q)) ∈ submoduleInProof_11 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ finsuppStrictBound).2.2.2 _ w1Impl).2
    have e3Impl := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (b2Impl ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, primrecGtUnpair⟩ := hB lam _ w1Impl
    have wittVector := (primrecGtUnpair (X ^ 2) (by linarith) (by linarith [D.sz]) (xLePow e3Impl (by linarith))).2
    rw [(hB lam _ (b1Impl.2.2 hball)).2.1 δ hδ] at u1 wittVector
    obtain ⟨γ, hγ, hr⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c hred _ u1
    have up : (X ^ 2) ^ cBImpl ≤ (X ^ 2) ^ (cBImpl + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (cBImpl + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨xLePow wittVector.1 up, xLePow wittVector.2.1 up, xLePow wittVector.2.2 up⟩ hγ hr
    have valuationBound_25 : ((X ^ 2) ^ (cBImpl + 1)) ^ eRImpl ≤ submoduleMatrix := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have j1Impl := (subSubmodule g r _ (D.mem m1)).2.2.2 δ hδ
    have hEqSubIffAddEqIdentity := (subSubmodule g r _ u1).2.2.2 γ hγ
    have z1Impl := ((modelInProof_3 g r _ ((prodEqMul g r).2.2.1 γ hγ).1).2.2.2 _ _ hEqSubIffAddEqIdentity).1 γ rfl N
      (((modelInProof_3 g r _ ((prodEqMul g r).2.2.1 δ hδ).1).2.2.2 _ _ j1Impl).1 δ rfl N complexInProof_20)
    have ad := (subSubmodule g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((sizeInProof g r).2.2 _ hr.1).2.2.1 _ ad).1 ad z1Impl
    have hG' := hG.mono (show (N + 2) ^ mulBoundInProof_3 ≤ submoduleMatrix by
      have : ((N : ℝ) + 2) ^ mulBoundInProof_3 ≤ submoduleMatrix := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * mulBoundInProof_3 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have ofNatCond : (submoduleMatrix : ℝ) ≤ ((submoduleMatrix + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 powBoundInProof_3
    exact ⟨m1, wordInProof (s2 _ γ _ _ (xLePow g1 (valuationBound_25.trans ofNatCond)) (xLePow g2 (valuationBound_25.trans ofNatCond)) hEqSubIffAddEqIdentity
      (wordInProof (s1 _ _ _ _ _ _ _ _ hG') (le2Impl submoduleMatrix).2)) (le2Impl _).2, N, γ,
      (hPowEqLeMulOfPosRight_3.trans q2Impl).trans (pow_le_pow_right₀ hZ1 (by omega)), complexInProof_20, hγ, xLePow g1 valuationBound_25, xLePow g2 valuationBound_25, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := (hC (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => primrecGtUnpair _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, primrecGtUnpair _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ eCImpl toNNRealSubmodule)) (Real.exp_pos _).le).trans q4Impl)
  obtain ⟨j0Impl, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j0Impl / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨f3Impl, f4⟩ := Finset.mem_filter.1 hj0
  obtain ⟨k1Impl, -, N, γ, k2Impl, k3, k4, k5, k6, q, v₀, s₀, 𝔥, U, L, frameInProof_6⟩ := key j (Finset.mem_range.1 f1)
  have ofNatCond_2 : (submoduleMatrix : ℝ) ≤ (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (powBoundInProof_3.trans addLePow)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), k1Impl,
    LieSubalgebra.toSubmodule_injective (f2.trans f4.symm), N, _, γ, k2Impl, toNNRealSubmodule.trans x2Impl, k3,
    (key j0Impl (Finset.mem_range.1 f3Impl)).2.1, k4, xLePow k5 ofNatCond_2, xLePow k6 ofNatCond_2, _, _, _, _, _, _, frameInProof_6.mono (powBoundInProof_3.trans addLePow)⟩
end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G
theorem factorialBoundSubmatrixIdentity (en : GaloisOrbitLemmas.ContainsSpecialLinearAevalIdentity) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (valuationEqOne_5 : GaloisOrbitLemmas.AevalIdentityArithmeticAction) (ch : GaloisOrbitLemmas.EqvSymCondition) (prop : GaloisOrbitLemmas.DifferentiableBoundCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) (subSubmodule : SubmoduleSubmoduleLieCondition_2) (logHeightBound : SubringLamCondition_3) (fix : CharZeroIsAlgClosedCondition) (adm : SubringSubalgebraCondition_7) (c1 : ContainsSpecialLinearSubring) (c2 : ContainsSpecialLinearSubmodule_4) (redMulBound : SubringLamCondition_5) (lamPowBound : submonoidSubgroupSubalgebra) :
    SubringLamCondition_4 := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.factorialBound hF₀.submatrixIdentity
  obtain ⟨_, -, hEImpl⟩ := valuationEqOne_5 (g + r)
  obtain ⟨cBImpl, k₂, hB⟩ := logHeightBound g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨isAdicCompleteIdeal_2, hCBound_3, hA⟩ := redMulBound g r c₀ R₀ hF₀ k₀
  obtain ⟨c, hJumpEqJumpLift, hc⟩ := GaloisOrbitLemmas.AddValuationCondition.cEqFactorial (((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) isAdicCompleteIdeal_2
  refine ⟨c * isAdicCompleteIdeal_2, (by
    have b0Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 29) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) k₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) k₃)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) k₄)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) hCBound_3)
    have pointSubmoduleLePow := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 29 hF₀.s)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 29) hF₀.factorialBound ?_)
    rw [hJumpEqJumpLift, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible exact pointSubmoduleLePow _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hCBound_3 hJumpEqJumpLift hF₀
  have hY := D.two
  obtain ⟨algebraMapInProof_154, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, hallImpl⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb algebraMapInProof_154
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, hHballHN, N, N', γ, hN, hN', hLogLeZ, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := hallImpl t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], hLogLeZ, hHballHN ▸ hSp,
    lamPowBound g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨hok, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have hAddLePmin : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (GaloisOrbitLemmas.AddValuationCondition.powLeExp_4 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ isAdicCompleteIdeal_2 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := expBound_145 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY hAddLePmin hN' eB
  obtain ⟨n, n1, n2Impl⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (cBImpl + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le hAddLePmin (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (cBImpl + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum hAddLePmin hN' hW hP
  have x1 : B ≤ B ^ (cBImpl + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have x2Impl : C * B ^ cBImpl * 1 ≤ B ^ (cBImpl + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right b2Impl (by positivity)
  have powBoundInProof_2 : B ^ cBImpl ≤ B ^ (cBImpl + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have smImpl : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (cBImpl + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans n2Impl
  obtain ⟨γ₀, p0⟩ := existsSubmoduleSystem_3 prodEqMul hγ
  obtain ⟨δ₀, p1⟩ := existsSubmoduleSystem_3 prodEqMul hδ
  have pp := p0.mul l2Impl prodEqMul p1
  have addBoundSel : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ submoduleInProof_11 (g + r) := fun t ht =>
    hok.2.2 (closedBall_subset_ball (by linarith [hok.1]) ht)
  have finsuppStrictBound := hok.2.2 (mem_ball_self hok.1)
  have hJImpl : Bd (Fintype.card (idealMvPowerSeries_2 (g + r)) * (Fintype.card (idealMvPowerSeries_2 (g + r)) * (N' * Real.exp Y) * N'))
      (castAddNatAdd (submoduleInProof_13 (γ * δ) (a.β a.c))) := by
    rw [((j2Impl _).2.2.2 δ _ finsuppStrictBound).2.2.2 γ, ((hValuationSubringGtPowerSeries _).2.2 γ).2 _ ((j2Impl _).2.2.2 δ _ finsuppStrictBound).2.1, hc0]
    exact cardInProof_3 (cardInProof_3 (iffCast.2 g1) hb) (iffCast.2 g2)
  have z0 : ∀ t ∈ P, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (arithmeticActionImpl (γ * δ).1 (tLeNatAbs lam (a.β t₀)))) (arithmeticActionImpl (γ * δ).1 (tLeNatAbs lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := hallImpl t ht
    obtain ⟨a3, a4Impl⟩ := arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem a1)
    obtain ⟨ackBound_2, ackBound_3⟩ := arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem hT₀)
    rw [a4Impl, ackBound_3]
    exact arithmeticActionInProof_12 l2Impl prodEqMul modelInProof_3 hγ ((subSubmodule g r _ ackBound_2).2.2.2 γ hγ) (by rw [hHballHN, ← a2]; exact (subSubmodule g r _ a3).1)
  rw [← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp hJImpl z0 hG
  generalize γ₀ * δ₀ = infinitePlaceInProof at pp
  have pc : ∀ ω, BoundaryStabilizerBlock (mulAutConj κ ρ ω) (mulAutConj infinitePlaceInProof π ω) := fun ω => (pp.mul l2Impl prodEqMul (D.baseVarInProof_4 ω)).mul l2Impl prodEqMul (pp.fderivIdentity l2Impl prodEqMul)
  have singleIdentity : ∀ ω, arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀))) = arithmeticActionImpl κ.1 (arithmeticActionImpl (ρ ω).1 (tLeNatAbs lam (a.β t₀))) := fun ω => by
    rw [← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof (pc ω).1 pp.1 (D.mem hT₀)).2, ← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof pp.1 (D.baseVarInProof_4 ω).1 (D.mem hT₀)).2,
      GaloisOrbitLemmas.mulIdentity_386, inv_mul_cancel_right]
  have frameInProof_8 : ∀ w ∈ submoduleInProof_11 (g + r), Eqv (3 * 2 ^ k') (sym (submoduleInProof_13 κ (a.β a.c))) (sym w) → MvPowerSeriesMonomialCondition (B ^ cBImpl) (tLeNatAbs lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B b1Impl (D.sz.trans b3Impl) (xLePow
      ((((hEImpl _ ((j2Impl _).2.2.2 κ _ finsuppStrictBound).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ hJImpl) pointSubmoduleLePow)⟩
  have up : ∀ T : Pt (g + r), MvPowerSeriesMonomialCondition (B ^ cBImpl) T → MvPowerSeriesMonomialCondition (B ^ (cBImpl + 1)) T := fun T h =>
    ⟨h.1, xLePow h.2.1 powBoundInProof_2, xLePow h.2.2.1 powBoundInProof_2, xLePow h.2.2.2.1 powBoundInProof_2, xLePow h.2.2.2.2 powBoundInProof_2⟩
  have hDifferentiableIdentity_3 : ∀ i j, Differentiable ℂ fun w : submoduleInProof_9 (g + r) => tLeNatAbs lam w i j := fun i j => by
    have : Differentiable ℂ fun w : submoduleInProof_9 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have valuationBound_4 : ∀ ω, SubGenBotBotMemCases A (c₁ + 1) ω → MvPowerSeriesMonomialCondition (B ^ cBImpl) (arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) ∧
      AevalNormCondition (closedBallMembership ⊥ (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) (B ^ (cBImpl + 1)) ((1 / 4) ^ n)
        (arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a hok).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, s3Impl⟩ := ((ch _ k' a hok).1 _ s1).2.2 _ _ ((hValuationSubringGtPowerSeries _).2.2 κ).1 fun v hvImpl => ((j2Impl _).2.2.2 κ v hvImpl).2.1
    have w1Impl := ((j2Impl _).2.2.2 (ρ ω) _ (addBoundSel t₀ hball)).2.1
    rw [singleIdentity, ← (hB lam _ (addBoundSel t₀ hball)).2.1 _ (D.baseVarInProof_4 ω).1, ← (hB lam _ w1Impl).2.1 κ pp.1]
    have s4Impl := frameInProof_8 _ ((j2Impl _).2.2.2 κ _ w1Impl).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) s3Impl
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨s4Impl, up _ s4Impl, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (tLeNatAbs lam w)) M P s2 (hF _ hDifferentiableIdentity_3) s3Impl
      (fun w hw he => hM _ (up _ (frameInProof_8 w hw he))) (fun t ht => ⟨(hallImpl t ht).1, h0 _ (by
        rw [GaloisOrbitLemmas.arithmeticActionEq, (hB lam _ (addBoundSel t (hallImpl t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, SubGenBotBotMemCases A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (valuationBound_4 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, arithmeticActionEqEval] at v1
  have s0 : OptimalSubvarieties.rankLeMinpoly (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀))) ∈ pNeEval g := v1.1.right
  have F := GaloisOrbitLemmas.famGt_5 l2Impl D.pure fun _ => infinitePlaceInProof
  have hm : ∀ T ∈ 𝒯, (fun _ => OptimalSubvarieties.rankLeMinpoly (arithmeticActionImpl κ.1 T)) ∈ GaloisOrbitLemmas.valuationStrictBound (fun _ => infinitePlaceInProof) '' ((fun T _ => OptimalSubvarieties.rankLeMinpoly T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (mulAutConj κ ρ) (mulAutConj infinitePlaceInProof π) _ A _ _ N' 𝔥 _ _ F D.gen (b1Impl.trans x1) (b4Impl.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (valuationBound_4 ω (wd ω hω)).1
      have a3 : OptimalSubvarieties.rankLeMinpoly _ ∈ pNeEval g := a1.2
      rw [(pc ω).rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap v1.1] at a2 a3
      have a4Impl := (hE _ s0).1 (mulAutConj infinitePlaceInProof π ω)
      exact ⟨iffCast.1 (xLePow (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (a4Impl x).le) x2Impl),
        iffCast.1 (xLePow (((hE _ a3).2.2.2 _ s0).1 _ 1 (castMatrix ℝ (mulAutConj infinitePlaceInProof π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← a4Impl, Matrix.mulVec_mulVec, castMatrixEqOne_4, Matrix.one_mulVec]) x2Impl)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap v1.1) (fun ω ⟨L, a1, a2⟩ => (valuationBound_4 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (smImpl _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (b1Impl.trans x1) (b4Impl.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (valuationBound_4 ω (wd ω hω)).2
    (by rw [singleIdentity]; exact pu _ (hm _ (D.adjoinLeSubmodule ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.adjoinLeSubmodule ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact mulIdentity_32 hx (pu τ hτ).2.2) (by positivity) (smImpl _ (Nat.le_add_left _ _))
  have a2 := arithmeticActionInProof_12 l2Impl prodEqMul modelInProof_3 (pp.fderivIdentity l2Impl prodEqMul).1 (derivationInProof_5 κ ((subSubmodule g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [singleIdentity, ← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof (pp.fderivIdentity l2Impl prodEqMul).1 pp.1 (D.mem (D.adjoinLeSubmodule ω _ hT₀))).2, inv_mul_cancel, arithmeticActionEqEval] at a2
end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
end
