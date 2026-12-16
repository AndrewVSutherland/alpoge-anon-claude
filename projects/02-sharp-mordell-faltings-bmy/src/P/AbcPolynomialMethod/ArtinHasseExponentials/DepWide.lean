import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.E.ConstantFamily
open FiniteMassSubmoduleSystem SubmoduleSystem
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)

private theorem depMvPolynomial_5 {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionImpl t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WittCoordinatePolynomials.elimInr dep → WittVectorSubfieldCarrier S.p) (T : Finset ι)
    (homogeneousComponentMemMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ aevalEqZero_3 dep T, (S.P.A + S.P.Δ - 3 - WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β) →
      (S.m.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (ha : WittCoordinatePolynomials.finsuppWeight S.p (WittCoordinatePolynomials.valuationLtOne_2 T) a ≤
      θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) {J : S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddImpl + β.1.2)) :
    (S.oneLeValuation t).subInProof_3 (WittCoordinatePolynomials.val (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((aevalEqZero_3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mulIdentity_15, Sub.mulIdentity_15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolynomialLeDep a t)).trans (S.depSubmodule_2 hJImpl _))).trans ?_
  refine S.m.a.G.sBound_3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homogeneousComponentMemMove _ _ ?_
  have powNeZero : ∀ β ∈ aevalEqZero_3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapInProof (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddImpl + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (ProbabilityTheoryMeasureRealMonoTheory.castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [ProbabilityTheoryMeasureRealMonoTheory.comapIdentity_17 S d w β, (ProbabilityTheoryMeasureRealMonoTheory.powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, ProbabilityTheoryMeasureRealMonoTheory.elimInrIdentity] at ha
  simp only [← ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityIdentity_32, ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityEqSum] at ha
  have card : ((aevalEqZero_3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem depLeLift_2 {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionImpl t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WittCoordinatePolynomials.elimInr dep → WittVectorSubfieldCarrier S.p} {e : WittCoordinatePolynomials.idealMvPowerSeries (PrimeFieldClosure S.p) dep}
    (T : Finset ι) (θ : ℝ) (htrImpl : MatrixValueZModIntCastData S.ddImpl S.m.a.T S.h.ϱ e x)
    (homogeneousComponentMemMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ aevalEqZero_3 dep T, (S.P.A + S.P.Δ - 3 - WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β) →
      (S.m.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WittCoordinatePolynomials.submoduleDep_10 S.p dep (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.valuationLtOne_2 T)
        (θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).map (LinearMap.mulLeft (intermediateFieldAlgebraicClosure S.p) e) ≤
      ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift (S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (ProbabilityTheoryMeasureRealMonoTheory.mvPolynomialLeU fun a ha => ?_)
  obtain ⟨J, hJImpl, err⟩ := htrImpl
  have main := (depMvPolynomial_5 S h x T homogeneousComponentMemMove ha hJImpl).trans (ProbabilityTheoryMeasureRealMonoTheory.liftBound_6 _)
  have small := (ProbabilityTheoryMeasureRealMonoTheory.logLeMax err ((S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P))
  rw [← Sub.mulIdentity_15] at small
  have total := (Sub.addBound_11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem depBound_27 {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionImpl t C₀) {y : ι → WittVectorSubfieldCarrier S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalIdentityDepData S y T Y) (θ : ℝ) :
    S.subDep t (WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N (WittCoordinatePolynomials.submoduleDep_4 dep (PrimeFieldClosure S.p) y (WittCoordinatePolynomials.valuationLtOne_2 T)
        (θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ))) ≤
      S.existsAlgebraicIndepOnInjective t (S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P) := by
  obtain ⟨x, e, realInProof_21, tr, mv⟩ := hY.move
  rw [← realInProof_21.2 _ S.cutValuePosLe]
  refine singleIdentityIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ le_sup_right (depLeLift_2 S h T θ tr mv hφ)

private theorem depBound_29 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalIdentityDepData S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N (WittCoordinatePolynomials.submoduleDep_4 dep (PrimeFieldClosure S.p) y (WittCoordinatePolynomials.valuationLtOne_2 T) θ) ≤
      WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N (WittCoordinatePolynomials.submoduleDep_4 dep (PrimeFieldClosure S.p) y (WittCoordinatePolynomials.valuationLtOne_2 T) θ') := by
  obtain ⟨x, e, realInProof_21, -⟩ := hY.move
  rw [← realInProof_21.2 _ S.cutValuePosLe, ← realInProof_21.2 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrankEqDep_6 (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N
        (WittCoordinatePolynomials.submoduleDep_4 dep (PrimeFieldClosure S.p) y (WittCoordinatePolynomials.valuationLtOne_2 T) θ)) : ℝ) =
      ProbabilityTheoryMeasureRealMonoTheory.logLeFinrank S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β) θ := by
  rw [WittCoordinatePolynomials.finrankEqDep, ProbabilityTheoryMeasureRealMonoTheory.logLeFinrank]
  simp only [ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityIdentity_32]
  exact congrArg (fun s : Set (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) => (s.ncard : ℝ))
    (Set.ext fun a => (ProbabilityTheoryMeasureRealMonoTheory.ptsIff S _ θ a).symm)

private theorem depBound_28 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalIdentityDepData S y T Y)
    (θ : ℝ) : rank (S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P) - rank (S.X.idealMvPowerSeries S.P) ≤
      (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (CoeffEvalCondition (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
        (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ

theorem depWide_2 : ComparisonConstantDiagonalCondition := by
  intro depInProof_140 encardBoundDep encardBound_2 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := ProbabilityTheoryMeasureRealMonoTheory.submoduleGtAevalIdentity hT
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ with hIcoMembership
  set Z := S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P with hZImpl
  set b := fun c : ℝ => WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N
    (WittCoordinatePolynomials.submoduleDep_4 dep (PrimeFieldClosure S.p) y (WittCoordinatePolynomials.valuationLtOne_2 T) c) with hb
  have below : S.subDep t (b θ') ≤ S.existsAlgebraicIndepOnInjective t Z := depBound_27 S h hY θ
  have hIioIdentity : S.subDep t (b θ') ≤ S.subDep t (b θ) :=
    ProbabilityTheoryMeasureRealMonoTheory.leRflSubmoduleLe S t (depBound_29 S hY (show θ' ≤ θ by linarith))
  have triImpl := RealValuedLattice.relBound_4 (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t (b θ')) (S.subDep t (b θ))
  rw [RealValuedLattice.supCommInfCommEq _ (S.subDep t (b θ')), RealValuedLattice.subIdentity_3 below, RealValuedLattice.subIdentity_3 hIioIdentity] at triImpl
  simp only [subCardEq, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, hb, finrankEqDep_6] at triImpl
  have len := (abs_le.1 (depInProof_140 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.interSubsetLeftEventuallyLELe))).2
  have sizeZMod := depBound_28 S hY θ
  have flat := (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
    (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ))).2
  have cut := (ProbabilityTheoryMeasureRealMonoTheory.zModBound_5 S _ (c := θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityTheoryMeasureRealMonoTheory.zModLeAnalyticAt h hτ θ'
  have high := encardBound_2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxInProof_22 (subgroupEquivEval dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P = maxInProof_28 (subgroupEquivEval dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P +
      20 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε * S.X.analyticAtInProof S.P + maxInProof_26 (subgroupEquivEval dep) * S.P.ε * S.X.analyticAtInProof S.P +
      maxInProof_35 (subgroupEquivEval dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtInProof S.P) := by
    simp only [maxInProof_22, Arithmetic.E.ConstantFamily.subgroupEquivEval]; ring
  show _ ≤ maxInProof_22 (subgroupEquivEval dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P
  rw [split]
  linarith

end Arithmetic.AllDegreesForm
