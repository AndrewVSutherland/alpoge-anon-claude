import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToEPad
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
open Ideal (mem_span_singleton)
open PureShimura.FrobeniusLifts (flatInProof_2)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {L L' N : ℕ}
  {a a' c : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {κ κ' : FlipCondition D.n (expAevalIdentity p)} {y y' : MatrixMvPolynomialCondition D.n ℝ} {U V : supportSup e} {γ : memPts D.n}
def MvPolynomialTopCondition_116 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, IsRegularIsAdicCompleteCondition p A → Lift p φ →
  matrixInProof_3.Lift a ψ → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → IsUnit (coeffEqSum e.H e.μ ((e.Φ a ψ).map x))
theorem matrixInProof_503 (ty : MvPolynomialTopCondition_4) (matrixInProof_23 : MvPolynomialTopCondition_12) : MvPolynomialTopCondition_116 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax ty)) <| mvPolynomialDepGt matrixInProof_23 <| mvPolynomialTop fun D C p _ e _ h3 _ matrixInProof_23 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((matrixInProof_23 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((matrixInProof_23 L a m).2 ψ l').1 A _ _ _ _ (PureShimura.FrobeniusLifts.spanInProof_2 mvPolynomialIsHomogeneous (by omega) pa) (PureShimura.FrobeniusLifts.spanInProof_3 l l')).2 Y t).2.1
  refine isUnitInProof_2 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← mapDetIsRegularEq, ← mapDetIsRegularEq, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (idealValuationSubring p A)) = (1 : FlipCondition _ A).map (Ideal.Quotient.mk (idealValuationSubring p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def MvPolynomialTopCondition_195 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ → subgroupEquiv_3 a a' x x' Γ ∧
  ∀ φ, matrixInProof_3.Lift a' φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a' φ).map x'))
theorem matrixInProof_621 (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (h : MvPolynomialTopCondition_116) (matrixInProof_23 : MvPolynomialTopCondition_12) (fb : MvPolynomialTopCondition_2) (cn : MvPolynomialTopCondition_16) (cm : MvPolynomialTopCondition_70) (rtImpl : MvPolynomialTopCondition_22) : MvPolynomialTopCondition_195 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt h <| mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax fb)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cn)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cm)) <| mvPolynomialDepGt rtImpl <|
    mvPolynomialTop fun D C p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ cm _ cn _ fb _ matrixInProof_23 _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := matrixInProof_23 _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := matrixInProof_23 _ a' m'
  obtain ⟨-, finrankEqSubmodule, -, hCardIdentity_7, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have amInProof := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.toRingHomSubtype U (valuationSubringInProof_3 w _) hCardIdentity_7
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, i3Impl, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', continuousLinearMapInProof, -⟩, subgroupInProof_2⟩ := fb _ _ _ amInProof U.S I.c.φ x' U.pad I.ok.1.pad.2
  have totalDegreeIffEval : U.MvPolynomialIsHomogeneousCondition_2 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (G'.map z)} := F.totalDegreeIffEval.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, e3Impl, ⟨a1, a2, a3⟩, b1Impl, b2Impl, b3Impl⟩ := submonoidClosure rtImpl c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.toRingHomSubtype (z.comp I.x) finrankEqSubmodule hCardIdentity_7
    have v := ((c2 0 I).2 _ _ z Z finrankEqSubmodule hCardIdentity_7 q).1 (nonsingInvMulCancelRightKerRange a1.1 a2 (diagonalInProof _) (a3 _ ⟨_, l₀, q⟩))
    have v' := b3Impl _ ⟨_, l₁, ringHomCompAssoc continuousLinearMapInProof v⟩
    have := gInProof (gInProof (a3 _ ⟨_, l₀, ringHomCompAssoc g1 v⟩) (derivationSubmodule_3 (N := N) (ν := ν) hr)) (mulNonsingInvCancelRightMulAssoc b1Impl.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (injectiveInProof_9 e.toLoc) e3Impl] at this
    refine ⟨?_, nonsingInvMulCancelRightKerRange b1Impl.1 b2Impl (diagonalInProof _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, l2Impl, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, continuousLinearMapInProof⟩
    (isUnitInProof_4 (singleEqAdd e.tosubmoduleInProof_7) U.pad.1 (subgroupInProof_2 _ continuousLinearMapInProof).1 fun i j r => inlLeExp (valuationSubringInProof_3 w _) zMod_11 totalDegreeIffEval fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, g0Impl, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := gInProof (mulNonsingInvCancelRightMulAssoc u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => nonsingInvMulMulNonsingInv u (i3Impl _)) g1 (mulNonsingInvCancelRightMulAssoc u g2) φ z _ _ pb l g0Impl
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ amInProof (fun i => flatInProof_2 (nonsingInvMulMulNonsingInv u (i3Impl _)) (F.fl _ _ _)) continuousLinearMapInProof
      (gInProof (mulNonsingInvCancelRightMulAssoc u g2) (padicIntIffAlgebraMap (valuationSubringInProof_3 w _) zMod_11 totalDegreeIffEval fun _ _ o => o.1)) φ z _ _ pb l g0Impl ((k₁ _ l2Impl).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (isUnitDet u')] at this)
def MvPolynomialTopCondition_136 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => PrimeMvPolynomialCondition_3 e fun b => ∀ η g β, PIntegralAutomorphism D p β → Over a b η g β → EtaleIdealCondition p η
theorem zMod_163 (nb : MvPolynomialTopCondition_19) (sp : MvPolynomialTopCondition_55) : MvPolynomialTopCondition_136 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt nb <| mvPolynomialDepGt sp <| mvPolynomialTop fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem matrixEtaleLam_2 (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (mvPolynomialSubring : IsHausdorffCondition) (toAffinePoint : PrimeMatrixCondition) (matrixInProof_23 : MvPolynomialTopCondition_12) (psImpl : MvPolynomialTopCondition_15) (f1 : MvPolynomialTopCondition_195) (rtImpl : MvPolynomialTopCondition_22) (hc : MvPolynomialTopCondition_59) (etaleLam : MvPolynomialTopCondition_136) (up : MvPolynomialTopCondition_108) : MvPolynomialTopCondition_17 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt psImpl <| mvPolynomialDepGt f1 <| mvPolynomialDepGt rtImpl <| mvPolynomialDepGt hc <| mvPolynomialDepGt etaleLam <| mvPolynomialDepGt up <|
    mvPolynomialTop fun D C p _ e _ h3 _ up _ etaleLam _ hc _ ⟨E₀, rtImpl⟩ _ f1 _ psImpl _ matrixInProof_23 M countableMvPolynomial a m a' m' N κ U x x' Γ F => by
  have P := zModValuationSubring_2 w zMod_11 F.totalDegreeIffEval
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((psImpl _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M countableMvPolynomial a m a' m' N κ U x x' Γ F).1, (f1 M countableMvPolynomial a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M countableMvPolynomial a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w zMod_11 mvPolynomialSubring,
    fun b submoduleInProof_8 c matrixInProof_8 γ k η g η' g' o o' A _ z ζ caImpl ez => ?_⟩
  · rw [← u, ← unfoldSearchProcedureGt, inlLeExp (valuationSubringInProof_3 w _) zMod_11 F.totalDegreeIffEval (g := 0) fun v s ⟨α, y, o, t⟩ => injectiveInProof_9 _ ((unfoldSearchProcedureGt (e.ι.comp v) _ _ _ _ f).trans (by
      rw [ringHomCompAssocEq s, h α y _ _ _ (submonoidClosure rtImpl countableMvPolynomial m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h3Impl, h4⟩ := toAffinePoint p _ _ U.S η mvPolynomialIsHomogeneous ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ (etaleLam M countableMvPolynomial c matrixInProof_8 M countableMvPolynomial a' m' η g 1 submoduleSystem_7 o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ caImpl ez
  have hm : MvPolynomialIsHomogeneousCondition U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w zMod_11 mvPolynomialSubring hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := matrixInProof_23 _ c matrixInProof_8
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h3Impl, ?_⟩
  rw [← h3Impl] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, evalIff_3 (isUnitDet g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.totalDegreeIffEval.mono fun s _ ⟨α, r, q, t⟩ => ⟨algebraMapIffMul γ * α, r, oneMulMulAssocMap k q, ?_⟩, fun φ φ' d => flatInProof_2 (flatInProof_2 (F'.fl φ (.id _) d)
    (nonsingInvMulMulNonsingInv u (valuationBoundFlatMap (k₀ _ l₀).1 o h1 y φ₀ _ d))) (valuationBoundFlatMap (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c matrixInProof_8 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine matrixInProof_339 h3 l k o' (adjoinIffSingleIdentity h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (isUnitDet u), Matrix.map_mul] at t)
theorem zModMono (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (on : MvPolynomialTopCondition_77) : MvPolynomialTopCondition_111 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt on <|
    mvPolynomialTop fun D C p _ e _ h3 _ on _ isHomogeneousIdentity M countableMvPolynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine zModValuationSubring_2 w zMod_11 (F₁.totalDegreeIffEval.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (isHomogeneousIdentity M countableMvPolynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (ringHomCompAssocEq s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, oneMemPow, -, -, -, powBoundInProof_18⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existsSubMembership_2 (fun _ => existsSingleNormNonneg k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [eIdentity_3 h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨matrixEqv l k₁ t, M, countableMvPolynomial, a, m, a₁, m₁, U, x, x₁, _, F₁.continuousAtGt (isSymmInProof t2), z, s, monoInProof_7 (isSymmInProof t2) t⟩
    ⟨matrixEqv l k₂ t₂, M, countableMvPolynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.continuousAtGt (isSymmInProof s2), z, s, monoInProof_7 (isSymmInProof s2) t₂⟩
    M countableMvPolynomial a₁ m₁ M countableMvPolynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [mulIdentity_6, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18] at v₂
  refine ⟨algebraMapIffMul γ, _, ofRealIdentity_14 cd hb' k, subMembershipAddIff k, ?_, E₁, E₂, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ v₁, v₂, ?_⟩
  · have := expSym_7 (iffSubZeroCastOne.1 k₁.2.2) (expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_127 γ) (isSymmInProof t2)) (matrixIdentity_17 (p := p) (algebraMapIffMul γ) α ▸ s2))
    rwa [mul_assoc, mulEqOne_4 h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : subringInProof_4 e => z * idealEqFinrank α⁻¹) w₂
    simp only [castEqMatrix, Matrix.mul_assoc, mulEqOne_7 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura.PadicEtaleCharts
