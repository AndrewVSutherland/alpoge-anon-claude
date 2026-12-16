import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.MixedShimuraVarieties.ThetaFormComparison.FreeAlgebraLePow
import P.MixedShimuraVarieties.CutOutByForms.ContainsSpecialLinearLeSelfAdd
import P.MixedShimuraVarieties.CutOutByForms.Sound
import P.MixedShimuraVarieties.CutOutByForms.PtrHp
import P.MixedShimuraVarieties.DatumProducts.Subalgebra
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
open Matrix PureShimura MixedShimura Set MvPolynomial
open MixedShimura.SubmoduleFinAttributeCandData (IntegralIdentityLogCondition SubSubmoduleCondition submoduleSubmodule subMembershipSubalgebra intermediateFieldIdentity EncArrTopEncData)
open OptimalSubvarieties.JacobiForms (computableGtSub evalIff_2 closedInProof_2 valueNeZero_41)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition E rBound)
open MixedSiegelBounds.A (univCard univInProof_2 kkImpl)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open PureShimuraBounds.K (monoMvPolynomial subgroupEquivEval mulIdentity)

theorem cutOutInWeight_6 {n δ δ' : ℕ} {D : Datum n} {μ₀ Γ V} (h : CutOutInWeight D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem starIdentityMatrix (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (fx : SiegelOptimalBounds.subgroupRingAut) (comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (l1 : LieMinpolyIdentityCondition) (autInProof : IsAlgClosedDenCondition) (aevalIdentityElim : SubringBaseCondition_2) (pderivIdentity_3 : SubmoduleSymCondition_2)
    (fa : ∀ S, PureShimura.ContainsSpecialLinearCondition S → ModSpecTheory.subalgebraInProof_13 9 S) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (li : PureShimuraBounds.B.CardCondition_2) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition)
    (fst : commuteInProof.SubringSpanBoundCondition_2) (sr : commuteInProof.mvPolynomialIdeal_2) (adjoinEqIntermediateField : commuteInProof.MvPolynomialUnivCondition_3) (inlLeExp : commuteInProof.DynamicalSettingImpl) (sep : commuteInProof.PolynomialNatDegreeCondition) : LamCondition_15 := by
  rintro F S pxImpl ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ starIdentity_2 lv matrixInProof_60 gp δ
  have G := pxImpl.grImpl.tosubmoduleCompletion
  have hAckBound : 65536 ≤ R := starIdentity_2.2.2.1.1.1
  have maxLeMaxRightMap := ModSpecTheory.aevalIdentity_8 lv
  have powerSeriesCardLe : MixedSiegelBounds.subringInProof 7 g M := lv.mono (by norm_num) le_rfl
  have boundedDegreePolynomial := ((S.C B.D).base M lv.1 maxLeMaxRightMap).1
  have lm := aevalIdentityElim g M powerSeriesCardLe r B _ _ _ boundedDegreePolynomial
  obtain ⟨s0, mp, -⟩ := pderivIdentity_3 n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, hMinpolyIdentityPar, go⟩, -⟩, ⟨𝒯, minpolyIdentity⟩, par, -⟩ := lm
  obtain ⟨finrankEqProd, ⟨k, kl, bs⟩, -⟩ := pxImpl.nm.nm B.D M R starIdentity_2.2.2.1.1 ⟨lv.1, maxLeMaxRightMap, matrixInProof_60⟩
  have r1 := (rStrictBound G R).le
  have r2 := rBound 1 (F R)
  have finiteTypeEqSpec : MixedSiegelBounds.repEqTop g r M (F R) := ⟨(SiegelOptimalBounds.stepIffWIdentityLe 95 matrixInProof_60).trans (ackBoundPowBound G (m := 0) hAckBound le_rfl), starIdentity_2.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv finiteTypeEqSpec
  have addBound : E 3 R ≤ E 1 (F R) := (ackBoundPowBound G (m := 0) hAckBound le_rfl).trans r2
  have matrixInProof_23 : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ E 1 (F R) := (MixedSiegelBounds.BaseSubalgebraCondition.nLePow_8 (δ := 0) (hAckBound.trans r1) (Nat.le_of_add_right_le finiteTypeEqSpec.2)
    (Nat.le_of_add_left_le finiteTypeEqSpec.2) (matrixInProof_60.trans r1) (Nat.zero_le _) (MixedSiegelBounds.BaseSubalgebraCondition.cardLePow_10 g r M)).1
  have powBoundCastInjective : PureShimuraBounds.ContainsSpecialLinearImpl (δ + R) := le_add_left hAckBound
  have n1 : mulIdentity (monoMvPolynomial G powBoundCastInjective) (F R) 1 := ⟨G.mono le_add_self⟩
  have n2Impl : mulIdentity (monoMvPolynomial G powBoundCastInjective) (E 1 (F R)) 2 := ⟨ackBoundPowBound G (m := 1) (hAckBound.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs addBound matrixInProof_23 n2Impl
  have bbImpl : 65536 ≤ b := hAckBound.trans (r1.trans r2)
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := sr n D μ₀ p g r B 𝔲 e R starIdentity_2
  have constantCoeffEqAdd : commuteInProof.SubmoduleSystemMatrixCondition e b := ⟨t1.trans addBound, t2.trans addBound, fun i u v => PureShimuraBounds.B.logHeightBound_2 (t3Impl i u v) addBound, fun t u A A0Impl h i =>
    (univPiFinset t u A A0Impl h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 addBound) A0Impl)⟩
  have sc := freeAlgebraLePow (b := b) x comapIffValuation lv.1 maxLeMaxRightMap (by omega) bs
  have lw : commuteInProof.Lw e M (B.D.subMembership M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace adjoinEqIntermediateField := adjoinEqIntermediateField n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ bbImpl al (by omega) (kl.trans r2) constantCoeffEqAdd fs sc lw δ
  replace inlLeExp := inlLeExp n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ bbImpl al (by omega) (kl.trans r2) constantCoeffEqAdd fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) δ 0 := ⟨le_self_add⟩
  have toNNRealSubmodule : ∀ j ≤ 999, E j (δ + b) ≤ (monoMvPolynomial G powBoundCastInjective).mvPolynomialInProof_3 4 := fun j l => ackBoundPowBound G (m := 3) (le_add_left bbImpl) (subgroupEquivEval (monoMvPolynomial G powBoundCastInjective) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine cutOutInWeight_6 (δ := E 2 (δ + b)) (closedInProof_2 (X := MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (𝓕 := formsLe D.numberFieldEqOne μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((toNNRealSubmodule 2 (by norm_num)).trans ((monoMvPolynomial G powBoundCastInjective).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (valueNeZero_41 (X := MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (𝓕 := formsLe D.numberFieldEqOne μ₀ Γ _) (adjoinEqIntermediateField P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨finiteSet_3, hM⟩, -⟩ := a.b.conjInProof_5 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 a.l.extInProof_3 (a.b.extInProof_2 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S pxImpl.evalMemMul g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M powerSeriesCardLe _ f b ⟨⟨⟨finiteTypeEqSpec.1.trans r2, finiteTypeEqSpec.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le matrixInProof_23,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, MixedShimuraBounds.matrixInProof_221 starIdentity_2.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.aevalIdentity_2.θ z i = intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, subMembershipSubalgebra M ⊥ Z → EncArrTopEncData M Z N → MixedSiegelBounds.MvPolynomialUnivCondition (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (SiegelModularVarieties.F.dim (B.X r)
      (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := OptimalSubvarieties.matrixInProof_45.evalRoot _ hq ((g2 N).2 Z u v)
    rwa [show f.aevalIdentity_2.zilberPinkConjectureEqToL Z = _ from congrArg (SiegelModularVarieties.F.dim (B.X r) · Z) (OptimalSubvarieties.matrixInProof_45.formsEqEvalIff _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (autInProof n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (CharZeroSubmoduleCondition.evalEqSuccAbove.ge (mem_connectedComponentIn p))
  rw [CharZeroSubmoduleCondition.evalEqSuccAbove] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have toNNRealInProof := starIdentity_2.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := smImpl B.E R hAckBound ⟨toNNRealInProof.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (toNNRealInProof.2.1.2 i j k))⟩
  obtain ⟨N, submoduleMatrix, N2⟩ := (hc _ _ (containsSpecialLinearLeSelfAdd a denIsIntegral li starIdentity_2)).1 _ no.2
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) R 0 := ⟨le_add_self⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) (E 4 R) 1 := ⟨ackBoundPowBound G (m := 0) hAckBound le_add_self⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) c 4 := ⟨cl.trans ((PureShimuraBounds.K.powBoundInProof_5 G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) (F b) 3 := ⟨powBoundInProof_66 G (m := 2) n2Impl.le⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) (Fintype.card (OptimalSubvarieties.elimAddCases g r M)) 2 := ⟨matrixInProof_23.trans n2Impl.le⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) ((S.C B.D).r M) 1 := ⟨finrankEqProd.trans n1.le⟩
  have : mulIdentity (monoMvPolynomial G powBoundCastInjective) (kkImpl (Fintype.card (OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [kkImpl]; exact subgroupEquivEval _ _ _⟩
  have toSubringMembership : subMembershipSubalgebra M ⊥ (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀))) := ⟨_, _, ad, CharZeroSubmoduleCondition.botBound _, rfl⟩
  have elimInr_29 := s0.1 _ toSubringMembership
  have cW := univInProof_2 (univCard fx minpolyIdentity elimInr_29 (subgroupEquivEval (monoMvPolynomial G powBoundCastInjective) _ 9) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (deg _ ((monoMvPolynomial G powBoundCastInjective).mvPolynomialInProof_3 6) toSubringMembership
    ⟨_, _, ad, ⟨mvPolynomialInProof_200 denIsIntegral starIdentity_2 (subgroupEquivEval _ _ _), N, submoduleMatrix.trans (subgroupEquivEval _ _ _), N2⟩, rfl⟩) (subgroupEquivEval _ _ _))) (subgroupEquivEval (monoMvPolynomial G powBoundCastInjective) _ 11)
  have pr : ∀ Y ⊆ submoduleSubmodule (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀), ∀ z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M Y, ∃ y ∈ Y, SiegelModularVarieties.IdealIndRenameBindData (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M) y)
      (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M) z) ∧ z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := MixedShimura.xMembership_5 a (fun _ m => computableGtSub elimInr_29.1 (MixedShimura.xMembership (s m))) u
    exact ⟨y, i, (par _ (computableGtSub elimInr_29.1 (MixedShimura.xMembership (s i))) _ (computableGtSub elimInr_29.1 (MixedShimura.lieSubset s u))).2 j, j⟩
  have fb := ringHomBound fx minpolyIdentity (s0.1 _ f.spec.top) (subgroupEquivEval (monoMvPolynomial G powBoundCastInjective) _ 9) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (deg _ _ f.spec.top g1) (subgroupEquivEval _ _ _)) cW (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _)
    (fun _ => MixedShimura.xMembership) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have vandermondeEqProd : V ⊆ MixedShimura.hermitianDomain D μ₀ := computableGtSub (CharZeroSubmoduleCondition.countableSubfield_2 (D := D.numberFieldEqOne) v)
  have sV : e.σ '' V ⊆ submoduleSubmodule (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀) := (image_mono vandermondeEqProd).trans w.ge
  refine univInProof_3 ((MixedShimura.lieSubset sV).trans (computableGtSub elimInr_29.1)) fun z u m => ?_
  by_cases o : z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀))
  · obtain ⟨y, y1Impl, y2, hRLeY⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le y1Impl
    obtain ⟨φ, f1, f2, f3Impl⟩ := valueNeZero_41 (X := MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (𝓕 := formsLe D.numberFieldEqOne μ₀ Γ δ) v i fun j =>
      m (MixedShimura.lieSubset (singleton_subset_iff.2 (mem_image_of_mem _ j)) hRLeY)
    obtain ⟨j, t, j0Impl, symInProof, analyticAtGtPolynomial, hb, t0, tendstoGtAtTop_2⟩ := inlLeExp φ f1 μ i f3Impl
    rw [← w] at analyticAtGtPolynomial hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, p3Impl⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 maxLeMaxRightMap go boundedDegreePolynomial minpolyIdentity no elimInr_29 fb j0Impl analyticAtGtPolynomial hb _ y1Impl t0
    have : mulIdentity (monoMvPolynomial G powBoundCastInjective) j 4 := ⟨symInProof.trans (toNNRealSubmodule 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (subgroupEquivEval (monoMvPolynomial G powBoundCastInjective) _ 99), hd⟩, p1⟩, mt (evalIff_2 ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, maxInProof, -⟩ := pr _ sV z' u'
    exact (evalIff_2 ⟨d, P, hd, p1, rfl⟩ maxInProof).2 (p3Impl _ (sV (mem_image_of_mem _ i')) (tendstoGtAtTop_2 μ' (vandermondeEqProd i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := univInProof_2 cW ((monoMvPolynomial G powBoundCastInjective).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (MixedShimura.lieSubset sV u')).2 P i⟩
end MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
