import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG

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

theorem flatEqSubmoduleSystem {n l m m' : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'}
    {x y g} {d : ι → KillKillData A} {u : A →+* B} {δ : KillKillData B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, MvPowerSeriesLiftCondition H a b (d i) x y g) : MvPowerSeriesLiftCondition H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → MatrixMvPolynomialCondition n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← algebraMapIdentity_2, ← L.matrixMapSmulEq, ← L.sumIdentity_2]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : FlipCondition n A => c i • z.map u) (h i)

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {L L' N : ℕ}
  {a a' c : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {κ κ' : FlipCondition D.n (expAevalIdentity p)} {y y' : MatrixMvPolynomialCondition D.n ℝ} {U V : supportSup e} {γ : memPts D.n}
theorem submoduleSystem_7 : PIntegralAutomorphism D p 1 := ⟨1, Nat.coprime_one_left p, botLtIdentity⟩
theorem ringHomCompAssocEq {z} (s : z ∈ U.mvPowerSeries_2) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem zModValuationSubring_2 (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) {x x' Γ} (h : U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ α y, SingleLieSubalgebraCases e N α y ∧
    ConstVarSaturationData e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : matrixPowerSeries e N a a' κ U.j x x' Γ :=
  fun i f k => (zMod_11 p _ _ U (valuationSubringInProof_3 w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => aDvdB e.toLoc (by
    have := unfoldSearchProcedureGt (e.ι.comp z) U.j x x' Γ f
    rw [ringHomCompAssocEq s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem valuationSubringToIsHausdorff (w : SubringCountableCondition) (mvPolynomialSubring : IsHausdorffCondition) {x x' Γ} (h : dualNumber a b x x' Γ) (k : IsRegularIsAdicCompleteCondition p A) (u : U.S →+* A) :
    dualNumber a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := mvPolynomialSubring p _ _ U (valuationSubringInProof_3 w _)
  flatEqSubmoduleSystem (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem mulIdentity.pull {x π} (h : mulIdentity a U x) (k : MvPolynomialIsHomogeneousCondition U V π) : mulIdentity a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.jjImpl z).trans u)⟩
theorem AddSubgroupDiffDifferentiableData.pull (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (mvPolynomialSubring : IsHausdorffCondition) {x x' Γ π} (F : AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ) (k : MvPolynomialIsHomogeneousCondition U V π) :
    AddSubgroupDiffDifferentiableData a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (mapDetIsRegularEq π).symm⟩,
    ((zMod_11 p _ _ U (valuationSubringInProof_3 w _)).2 V π k).1 _ F.totalDegreeIffEval, valuationSubringToIsHausdorff w mvPolynomialSubring F.fl V.pad π⟩
theorem monoInProof_7 {ξ finiteIndexInProof Γ} (h : SubfieldCoprimeCondition L κ κ') (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) : ConstVarSaturationData e N a a' κ' α y ξ finiteIndexInProof Γ := ⟨t.1, expSym_2 t.2.1 h, t.2.2⟩
theorem AddSubgroupDiffDifferentiableData.continuousAtGt {x x' Γ} (F : AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ) (h : SubfieldCoprimeCondition L κ κ') : AddSubgroupDiffDifferentiableData a N a' κ' U x x' Γ :=
  ⟨F.nb, F.totalDegreeIffEval.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, monoInProof_7 h t⟩, F.fl⟩
theorem existsSubMembership_2 {ξ finiteIndexInProof Γ E} (k : ∀ q, PosLinMonLinData q 1 κ) (t : ConstVarSaturationData e N a a' κ α y' ξ finiteIndexInProof Γ) (o : a.subringInProof_3 ξ y E) :
    ∃ γ ∈ D.subMembership L, ConstVarSaturationData e N a a' κ (α * algebraMapIffMul γ) y ξ finiteIndexInProof Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ mulApplyOfRealAdd t1 (subMembershipAddIff g), ?_, _, F', o, by rwa [mulIdentity_6, arithmeticActionMulIdentity], by
    rw [castEqMatrix, castInProof_4, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [matrixIdentity_17]
  exact expSym_2 (expSym_7 (fun _ => matrixInProof_127 γ) t2) (by simpa only [mul_one] using mulSubZeroLeOne k (matrixInProof_200 g mvPolynomialIsHomogeneous))
theorem matrixEqv {ξ finiteIndexInProof Γ} (l : 3 ∣ L) (k : κ ∈ existsSingle D p 3) (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) : matrixInProof_3.Eqv p 3 α 1 :=
  eqvInProof_5 three_pos (expSym_2 (monoOneDivisibility l t.2.1) (by rw [matrixIdentity_22]; exact k.2.1))
theorem adjoinIffSingleIdentity (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.subringInProof_3 ζ y' E)
    (t : ConstVarSaturationData e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : ConstVarSaturationData e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := subringEqSubtype_2 h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := subringArithmeticAction k u
  rw [← adjoinIff y', ← s] at u'
  obtain ⟨_, r, q⟩ := subringEqSubtype_2 h3 l o u'
  rw [adjoinIff] at r
  rw [eIdentity_3 h3 l r v', singleIdentity_4, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem matrixInProof_339 (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.subMembership 3) {η g ξ ζ Γ} (o : Over c a' η g (algebraMapIffMul γ)) (t : ConstVarSaturationData e N a c κ α y ξ ζ Γ) :
    ConstVarSaturationData e N a a' (matrixInProof_10 p (algebraMapIffMul γ) * κ) (algebraMapIffMul γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := subringEqSubtype_2 h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ mulApplyOfRealAdd (subMembershipAddIff k) t1, by rw [matrixIdentity_17]; exact mulSubZeroLeOne (fun _ => matrixInProof_127 γ) t2, F, E, v, by rwa [mulIdentity_6], by
    rw [castEqMatrix, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem derivationSubmodule_3 {s ν} (h : s ∈ EvalMeasurableSetCondition e) : CommuteIsHomogeneousCondition e.toRingHomSubtype (derivationSubmodule p e.H e.μ _) (derivationSubmodule p e.H e.μ _) (s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) := by
  rw [CommuteIsHomogeneousCondition, Matrix.map_mul, h.2, diagonalMapMapZeroEq]
  obtain ⟨s, rfl⟩ := gEqDiagonal h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def filterInProof_11 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, IsRegularIsAdicCompleteCondition p A → Lift p φ →
  matrixInProof_3.Lift a ψ → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → IsUnit (coeffEqSum e.H e.μ ((e.Φ a ψ).map x))
theorem relIndexIdentity (ty : PointsUniformCondition) (matrixInProof_23 : MatrixLiftCondition_2) : filterInProof_11 := submoduleAbsLeGt (toE (toP ty)) <| submoduleAbsLeGt matrixInProof_23 <| langSilvermanConjectureCanonical fun D C p _ e _ h3 _ matrixInProof_23 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((matrixInProof_23 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((matrixInProof_23 L a m).2 ψ l').1 A _ _ _ _ (PureShimura.FrobeniusLifts.spanInProof_2 mvPolynomialIsHomogeneous (by omega) pa) (PureShimura.FrobeniusLifts.spanInProof_3 l l')).2 Y t).2.1
  refine isUnitInProof_2 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← mapDetIsRegularEq, ← mapDetIsRegularEq, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (idealValuationSubring p A)) = (1 : FlipCondition _ A).map (Ideal.Quotient.mk (idealValuationSubring p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def SubgroupEquivMatrixCondition_2 : Prop := SubgroupTopCondition_2 fun e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ → subgroupEquiv_3 a a' x x' Γ ∧
  ∀ φ, matrixInProof_3.Lift a' φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a' φ).map x'))
theorem isHomogeneousEqEval_5 (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (h : filterInProof_11) (matrixInProof_23 : MatrixLiftCondition_2) (fb : MvPolynomialSubringCondition_2) (cn : IsUnitSubringCondition) (cm : RingHomLiftCondition) (rtImpl : LogHeightCondition) : SubgroupEquivMatrixCondition_2 :=
  submoduleAbsLeGt h <| submoduleAbsLeGt matrixInProof_23 <| submoduleAbsLeGt (toE (toP fb)) <| submoduleAbsLeGt (toE (toP cn)) <| submoduleAbsLeGt (toE (toP cm)) <| submoduleAbsLeGt rtImpl <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ cm _ cn _ fb _ matrixInProof_23 _ h M c a m a' m' N κ U x x' Γ F => by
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
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (isUnitDet u')] at this
def SubmoduleSystemOverCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => PrimeMvPolynomialCondition_3 e fun b => ∀ η g β, PIntegralAutomorphism D p β → Over a b η g β → EtaleIdealCondition p η
theorem zModMatrix_9 (nb : mulIdentityEqMatrix) (sp : SubmoduleAdjoinCondition) : SubmoduleSystemOverCondition := submoduleAbsLeGt nb <| submoduleAbsLeGt sp <| langSilvermanConjectureCanonical fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem matrixEtaleLam (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (mvPolynomialSubring : IsHausdorffCondition) (toAffinePoint : PrimeMatrixCondition) (matrixInProof_23 : MatrixLiftCondition_2) (psImpl : InjectiveCondition) (f1 : SubgroupEquivMatrixCondition_2) (rtImpl : LogHeightCondition) (hc : FiniteIndexCondition) (etaleLam : SubmoduleSystemOverCondition) (up : MatrixRangeCondition) : SubgroupEquivMatrixCondition :=
  submoduleAbsLeGt matrixInProof_23 <| submoduleAbsLeGt psImpl <| submoduleAbsLeGt f1 <| submoduleAbsLeGt rtImpl <| submoduleAbsLeGt hc <| submoduleAbsLeGt etaleLam <| submoduleAbsLeGt up <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ up _ etaleLam _ hc _ ⟨E₀, rtImpl⟩ _ f1 _ psImpl _ matrixInProof_23 M countableMvPolynomial a m a' m' N κ U x x' Γ F => by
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
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (isUnitDet u), Matrix.map_mul] at t

theorem ofRealIdentity_14 {d} (c : d.Coprime p) (h : DenEqvCondition D D d β) (k : γ ∈ D.subMembership 3) : SingleLieSubalgebraCases e 0 (algebraMapIffMul γ) (algebraicIndependentEqZero β D.y₀) :=
  ⟨d, β, algebraMapIffMul γ * β, 1, 0, c, h, one_mul d ▸ mulApplyOfRealAdd (subMembershipAddIff k) h, rfl, ⟨⟨0, botLtIdentity⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.valueEqZero, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [singleIdentity_4, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, botLtIdentity, zero_mem _,
    fun x _ => by rw [L.valueEqZero, zero_mulVec], by simp⟩
theorem mapDomainEqDegree (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (isHomogeneousIdentity : SubgroupEquivMatrixCondition) (on : SubringPullCondition_2) : submoduleInProof_47 := submoduleAbsLeGt isHomogeneousIdentity <| submoduleAbsLeGt on <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ on _ isHomogeneousIdentity M countableMvPolynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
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
    exact (one_smul _ _).trans this

end PureShimura.PadicEtaleCharts
