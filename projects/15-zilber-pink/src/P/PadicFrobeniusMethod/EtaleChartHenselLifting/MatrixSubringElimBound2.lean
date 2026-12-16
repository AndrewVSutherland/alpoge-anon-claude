import P.PadicFrobeniusMethod.EtaleChartHenselLifting.IsUnitGtElim
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubringElimBound3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open MvPolynomial (eval₂Hom)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' L'' d : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {c : MvPolynomialTotalDegreeCondition e L''}
  {α β : FlipCondition D.n ℚ} {T : supportSup e} (κ : X.submoduleSubmonoidEnd e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem matrixSubringElimBound_5 (elimBound : SubringCountableCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e3Impl : IsHausdorffCondition) : MvPolynomialTopCondition_55 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( (matrixSubring elimBound).mono fun {D _ p _} e κ M countableMvPolynomial a ha M' cM' b hb => by
  have w := valuationSubringInProof_3 elimBound e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨etaleLamEval κ ha hb o, (aevalIdentity_7 (X.isUnitOneSmul o) x).1, kerRange (X.matrixIffOver o) x,
    (submoduleInProof_18.existsMatrixLift e ha).elim fun _ l => valuationBoundFlatMap (submoduleInProof_18.phiReplace e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.matrixNat ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb hEdge u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.subringEqSubtype κ.submoduleSubgroup (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (countableMvPolynomial.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := evalEqFderiv κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, isSymmOneUnivIdentity, q⟩ := powIdentity_2 (W := e.W) toAffinePoint w.1 ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ b.etaleLam
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := toAffinePoint p _ _ U.S η w.1 ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ (etaleLamEval κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := toAffinePoint p _ _ B₁ π₀ w.1 V.pad ((e3Impl p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (isSymmOneUnivIdentity i)).symm.trans (hEdge.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, zilberPinkConjectureEqToL, rfl⟩ := aevalIdentity_5 (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.jjImpl w₃).symm.trans s, o, o', hm, zilberPinkConjectureEqToL, ?_, ?_, evalGt_16 κ m m X.overInProof_6 e3Impl t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert evalGt_16 κ m hb o' e3Impl t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (hEdge.1 i))).symm)
end PureShimura.PadicEtaleCharts.N
