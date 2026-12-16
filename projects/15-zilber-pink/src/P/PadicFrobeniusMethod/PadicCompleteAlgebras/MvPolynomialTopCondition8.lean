import P.PadicFrobeniusMethod.PadicCompleteAlgebras.SubmoduleNontrivialCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition4
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.InstMaxElim
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.FrobeniusMatrices adjoinFiniteDimensional
open Lie (IsUnitCondition)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)
section
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N k : ℕ} {a b : MvPolynomialTotalDegreeCondition e L} {κ : FlipCondition D.n (expAevalIdentity p)} {U V T : supportSup e}
  {φ : a.R →+* a.R} {I : subringMvPowerSeries_4 a U φ k} {n : submoduleSystemCoprime e}
end
def MvPolynomialTopCondition_191 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ (r : subringPadicAlgCl e.toLoc) N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ b κ V π y g, submoduleInProof_7 N b κ I n V π y g → ∀ (f : U.S →+* PadicFrobenius.SubmoduleSystemMatrixCondition 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    baseVarInProof r.ρ (F.comp y) → submoduleInProof_12 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem matrixInProof_763 (w : SubringCountableCondition) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (matrixInProof_23 : MvPolynomialTopCondition_12) (psImpl : MvPolynomialTopCondition_15) (cn : MvPolynomialTopCondition_16) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (hc : MvPolynomialTopCondition_59) (ld : MvPolynomialTopCondition_120) : MvPolynomialTopCondition_191 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax PureShimura.FrobeniusLifts.instMaxValuationBound)) <| mvPolynomialDepGt psImpl <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cn)) <| mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt hc <| mvPolynomialDepGt (mvPolynomialToLoc ld) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax matrixSubringInstMax_4)) <|
    mvPolynomialTop fun D _ p _ e _ _ _ matrixSubringInstMax_4 _ ld _ hc _ isHomogeneousIdentity _ cn _ psImpl _ fb _ matrixInProof_23 r N M countableMvPolynomial a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, auImpl, F⟩ f Z hf hZImpl matrixInProof => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := matrixInProof_23 _ b m'
  have ok := ((matrixInProof_23 _ a m).2 _ l).1
  have amInProof := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.toRingHomSubtype U (valuationSubringInProof_3 w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, singleMembership, cm, -⟩ := isHomogeneousIdentity M countableMvPolynomial a m b m' N κ V _ _ _ F
  obtain ⟨n1, n2Impl⟩ := (matrixSubringInstMax_4 _ (valuationSubringInProof_3 w _).2.1).2 _ _ n hn
  have := R2Impl.mvPolynomialEqAdjoin r
  have := R2Impl.charZeroInProof_2 r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have psImpl := psImpl _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M countableMvPolynomial a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((psImpl _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((psImpl _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun hZImpl _).symm⟩
  have fl := F.fl
  have BallEncardCondition := isAlgebraicInProof_38 (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((n2Impl _ ((r.ι.comp f).comp U.j) r.ringHomDFunLike.1.1).mul ((isUnitDet I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← hZImpl, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), matrixCons hm, ← mul_assoc]
      exact isAlgebraicRange i z (A2 s t)
  rw [← pl.2.2.1] at singleMembership cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, i2Impl, i3Impl, G, g1, g2⟩ := I'.fr
  have natDegreeEqQ := I'.ok.1.pad.2
  obtain ⟨⟨G', continuousLinearMapInProof, -⟩, -⟩ := fb _ _ _ amInProof V.S I'.c.φ y V.pad natDegreeEqQ
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (isUnitDet u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok amInProof (valuationEqMinpoly p _ b.R b.t ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ b.etaleLam) pl auImpl
    (aIdentityAddMem (kerRange n1 _) (n2Impl _ _ V.pad.1) (aIdentityAddMem i2Impl (isUnitDet u).isRegular singleMembership)) (fun d => q ▸ PureShimura.FrobeniusLifts.flatInProof_2 (nonsingInvMulMulNonsingInv u (i3Impl d)) (fl φ φ₁ d)) continuousLinearMapInProof
    (q ▸ gInProof (mulNonsingInvCancelRightMulAssoc u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad natDegreeEqQ ⟨φ, l, g1⟩ ⟨φ₁, l₁, continuousLinearMapInProof⟩)) hf hZImpl matrixInProof
    (fun s => isAlgebraicRange i z (A1 s)) BallEncardCondition)
def MvPolynomialTopCondition_188 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 28)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N k, MatrixLiftCondition_4 e k fun I => ∀ n b κ V π y g, submoduleInProof_7 N b κ I n V π y g → ∀ z ∈ V.mvPowerSeries_2,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, matrixInProof_3.OverSpecOpensData b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem prodIdentityValuationSubring (w : SubringCountableCondition) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (psImpl : MvPolynomialTopCondition_15) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (mapDomainEqDegree : MvPolynomialTopCondition_111) (sp : MvPolynomialTopCondition_72) : MvPolynomialTopCondition_188 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt psImpl <| mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt mapDomainEqDegree <| mvPolynomialDepGt sp <|
    mvPolynomialTop fun D _ p _ e _ h3 _ sp _ mapDomainEqDegree _ isHomogeneousIdentity _ psImpl N k M countableMvPolynomial a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := prodIdentity_2 (valuationSubringInProof_3 w _) toAffinePoint mvPolynomialSubring s.2.2.1 s.2.2.1
  have finrankEqSubmodule := (valuationSubringInProof_3 w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' finrankEqSubmodule.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := submoduleInProof_500 w zMod_11 mvPolynomialSubring s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := submoduleInProof_500 w zMod_11 mvPolynomialSubring s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (isUnitDet u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((psImpl _ 0 b m' b m' _ _ _ _ _ _).2 (mapDomainEqDegree M countableMvPolynomial a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨q1Impl, _, c, c', q2Impl, q3Impl⟩ := sp M countableMvPolynomial b m' e.W (v.comp T.j) finrankEqSubmodule _ (mulMemExistsSingle k' (existsSingleMembership h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.mvPowerSeries_2, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (isHomogeneousIdentity M countableMvPolynomial a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (ringHomCompAssocEq hz)
      exact injectiveInProof_9 e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.jjImpl v).trans ((h1.jjImpl v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((q1Impl b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := q3Impl _ _ _ P (isUnitInProof_2 finrankEqSubmodule.2 isUnit_one (inlEqOne q2Impl d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl)
def MvPolynomialTopCondition_187 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 29)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => U.TrdegOverCondition → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ b κ V π y g, submoduleInProof_7 N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, submoduleInProof_7 N b κ I n U (.id _) y g
theorem matrixInProof_802 (w : SubringCountableCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (morSubalgebraEndGt : IntermediateFieldIsAlgClosed) (coeffIffRange : MvPolynomialTopCondition_39) (ar : MvPolynomialTopCondition_129) (matrixInProof_23 : MvPolynomialTopCondition_12) (hf : MvPolynomialTopCondition_116) (finrankEqSubmodule : MvPolynomialTopCondition_191) (evalEqSuccAbove : MvPolynomialTopCondition_188) : MvPolynomialTopCondition_187 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt (mvPolynomialToLoc coeffIffRange) <| mvPolynomialDepGt (mvPolynomialToLoc ar) <| mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt hf <| mvPolynomialDepGt finrankEqSubmodule <| mvPolynomialDepGt evalEqSuccAbove <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax PureShimura.FrobeniusLifts.instMaxValuationBound)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax matrixSubringInstMax_4)) <|
    mvPolynomialTop fun D _ p _ e _ _ _ matrixSubringInstMax_4 _ fb _ evalEqSuccAbove _ finrankEqSubmodule _ hf _ matrixInProof_23 _ ar _ ⟨r⟩ N M countableMvPolynomial a m U φ I l nb d n hn b κ V π y g s oneLtValuation h => by
  have W := valuationSubringInProof_3 w e.toLoc
  have hm := s.2.2.1
  have st := (((zMod_11 p _ _ U W).2 V π hm).2.2.1 d oneLtValuation).1
  have inj := injectiveInProof_19 st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (morSubalgebraEndGt p _ _ U W V π u hm d oneLtValuation).2 (fun z hz z' e1 => by
    obtain ⟨q1Impl, q2Impl⟩ := (evalEqSuccAbove N _ M countableMvPolynomial a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (mapDvdIsSaturatedDvd z c) (mapDvdIsSaturatedDvd z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun q1Impl r, congrFun₂ q2Impl i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, f3Impl⟩ := ar r _ U V π hm d oneLtValuation z hz
      refine uniformPoints_5 hu (finrankEqSubmodule r N M countableMvPolynomial a m U φ I l nb n hn b κ V π y g s f F f1 f3Impl (polyInProof_5.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := mapDvdIsSaturatedDvd F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun f3Impl v] at this
  obtain ⟨y, rfl⟩ := famEqConstantCoeff π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, auImpl, F⟩ := s
  rw [← matrixCons hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := mvPolynomialSubring p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, i2Impl, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, natDegreeEqQ⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', MvPolynomialIsHomogeneousCondition.idImpl, invMemNonunitsIff (matrixSubringInstMax_4 _ U.pad).1 inj auImpl, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad natDegreeEqQ l' ⟨φ, l, g1⟩
    (isUnitInProof_4 (singleEqAdd _) U.pad.1 ((fb _ _ _ ((matrixInProof_23 _ a m).2 _ l).1 U.S _ I.x U.pad natDegreeEqQ).2 G g1).1
      (nonsingInvMulCancelRightKerRange u i2Impl (t2 ▸ mulEqSubmodule (diagonalInProof _) (valuationSubringValuation t1.2)) g2))⟩, valuationSubringIsUnit_2 hm st F.totalDegreeIffEval, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := existsDerivation_4 W mvPolynomialSubring π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact sysMemMatrixCondition inj hd (F.fl φ φ' d'))
theorem matrixGenIdentity (w : SubringCountableCondition) (finrankIdentityNeZero : PrimeLiftCondition) (el : IdealIsAdicCompleteCondition) (ex : SubmonoidSubmoduleCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (morSubalgebraEndGt : IntermediateFieldIsAlgClosed) (coeffIffRange : MvPolynomialTopCondition_39) (ar : MvPolynomialTopCondition_129)
    (matrixInProof_23 : MvPolynomialTopCondition_12) (cn : MvPolynomialTopCondition_16) (genIdentity : MvPolynomialTopCondition_95) (ch : MvPolynomialTopCondition_109) (finrankEqSubmodule : MvPolynomialTopCondition_191) (evalEqSuccAbove : MvPolynomialTopCondition_188) (totalDegreeIffEval : MvPolynomialTopCondition_187) : MvPolynomialTopCondition_24 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt (mvPolynomialToLoc coeffIffRange) <| mvPolynomialDepGt (mvPolynomialToLoc ar) <| mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cn)) <| mvPolynomialDepGt genIdentity <| mvPolynomialDepGt ch <| mvPolynomialDepGt finrankEqSubmodule <| mvPolynomialDepGt evalEqSuccAbove <| mvPolynomialDepGt totalDegreeIffEval <|
    mvPolynomialTop fun D _ p _ e _ _ _ totalDegreeIffEval _ evalEqSuccAbove _ finrankEqSubmodule _ ch _ genIdentity _ cn _ matrixInProof_23 _ ar _ ⟨r⟩ N M countableMvPolynomial a m U φ I l nb n hn P hP pPImpl => by
  have W := valuationSubringInProof_3 w e.toLoc
  obtain ⟨-, pa, -, hCardIdentity_7, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((matrixInProof_23 _ a m).2 _ l).1 e.W rfl e.toRingHomSubtype U W hCardIdentity_7).2 (4 * N + 1) I).1
  have := R2Impl.mvPolynomialEqAdjoin r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, hIdealDivisibility, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 hIdealDivisibility
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := aevalIdentity_5 W e1 pa.2 this z
  replace hz : z ∈ U₁.mvPowerSeries_2 := (a1.jjImpl z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have hMatIdentity_2 : mulIdentity a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := genIdentity N M countableMvPolynomial a m U₁ φ I₁ l hMatIdentity_2 d1 n hn
  obtain ⟨f, F₀, f1, rfl, f3Impl⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, matrixInProof⟩ := ch N _ M countableMvPolynomial a m U₁ φ I₁ l hMatIdentity_2 n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.ringHomDFunLike.1 r.res.1
    (r.ringHomDFunLike.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (polyInProof_5.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun f3Impl _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.matrixInProof_50.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.matrixInProof_50.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', b1Impl, b2Impl, b3Impl, d2, n2Impl, b4Impl, rfl, pointSubmoduleLePow⟩ := evalEqFderiv W el ex toAffinePoint e1 mvPolynomialSubring zMod_11 s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.ringHomDFunLike.2.2.2 (finrankIdentityNeZero p 1 _ _ W.1 pa hCardIdentity_7).2.2.1.2 r.ringHomDFunLike.1.2
    (subtypeEqIdeal r.ringHomDFunLike.2.2.2 r.ringHomDFunLike.2.2.1.isPrime) (F := F) f3Impl (polyInProof_5.1 matrixInProof) fun o => ((morSubalgebraEndGt p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (evalEqSuccAbove N _ M countableMvPolynomial a m U₁ φ I₁ l hMatIdentity_2 n b κ V _ y g s z hz z' e1).1 i c cf
        refine finsuppEqS.1 (o.rec ?_ fun j => congrArg _ (E j))
        show idealSpan_2 (z.comp y) (mk _ h') = idealSpan_2 (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := idealSpan_2 (z.comp y)) (g := idealSpan_2 (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (idealSpan_2 _).toMonoidHom h = Units.map (idealSpan_2 _).toMonoidHom h))
      _ hz (uniformPoints_5 (.inl ⟨_, rfl⟩) (finrankEqSubmodule r N M countableMvPolynomial a m U₁ φ I₁ l hMatIdentity_2 n hn b κ V _ y g s f F f1 f3Impl matrixInProof))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ b1Impl
  obtain ⟨y₀, g₀, s₂⟩ := totalDegreeIffEval N M countableMvPolynomial a m U₂ φ I₂ l (P₂.2.1 ▸ hMatIdentity_2.pull b1Impl) d2 n hn b κ V₂ ω _ _
    ((submoduleIff_60 P₂ b3Impl).1 (b4Impl ▸ submoduleInProof_500 w zMod_11 mvPolynomialSubring s b2Impl)) n2Impl pointSubmoduleLePow
  obtain ⟨Q, -, q⟩ := ((zMod_11 p _ _ U W).2 U₂ _ (a1.comp b1Impl)).2.2.2 P ((idealValuationSubring p e.W).comap (constantCoeff.comp f')) hP inferInstance pPImpl le
  exact ⟨b, κ, U₂, _, _, _, (submoduleIff_60 P₁ b1Impl).2 ((submoduleIff_60 P₂ MvPolynomialIsHomogeneousCondition.idImpl).2 s₂), Q, q⟩)
theorem matrixZMod_29 (w : SubringCountableCondition) (finrankIdentityNeZero : PrimeLiftCondition) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (el : IdealIsAdicCompleteCondition) (ex : SubmonoidSubmoduleCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (morSubalgebraEndGt : IntermediateFieldIsAlgClosed) (coeffIffRange : MvPolynomialTopCondition_39)
    (ar : MvPolynomialTopCondition_129) (matrixInProof_23 : MvPolynomialTopCondition_12) (psImpl : MvPolynomialTopCondition_15) (hf : MvPolynomialTopCondition_116) (cn : MvPolynomialTopCondition_16) (ld : MvPolynomialTopCondition_120) (hc : MvPolynomialTopCondition_59) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (genIdentity : MvPolynomialTopCondition_95) (mapDomainEqDegree : MvPolynomialTopCondition_111) (sp : MvPolynomialTopCondition_72)
    (ch : MvPolynomialTopCondition_109) : MvPolynomialTopCondition_24 :=
  have a := matrixInProof_763 w valuationEqMinpoly matrixInProof_23 psImpl cn isHomogeneousIdentity hc ld
  have b := prodIdentityValuationSubring w toAffinePoint mvPolynomialSubring zMod_11 psImpl isHomogeneousIdentity mapDomainEqDegree sp
  matrixGenIdentity w finrankIdentityNeZero el ex toAffinePoint e1 mvPolynomialSubring zMod_11 morSubalgebraEndGt coeffIffRange ar matrixInProof_23 cn genIdentity ch a b (matrixInProof_802 w mvPolynomialSubring zMod_11 morSubalgebraEndGt coeffIffRange ar matrixInProof_23 hf a b)
end PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory
