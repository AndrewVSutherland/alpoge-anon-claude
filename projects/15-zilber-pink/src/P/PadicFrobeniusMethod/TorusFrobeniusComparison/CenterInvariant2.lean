import P.PadicFrobeniusMethod.TorusFrobeniusComparison.RelativeInequalityAt2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.EpsPadTheory
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt IsLocalRing
open Ideal (mem_span_singleton)
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {k : ℕ} {J J' : CoprimeSupportSupMatrixToEData e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : FlipCondition D.n ℚ} {E E₀ : subringInProof_4 e} {g g' s ε : submoduleSystemCoprime e} {𝔥 : filterInProof_5}
def KeepKeepData (J : CoprimeSupportSupMatrixToEData e k) (z : J.U.S →+* e.W) (ε : submoduleSystemCoprime e) : Prop := IsUnitCondition e.H.L ε ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε ∧ ∃ G,
  repEqZero p e.H (e.subMemSubmodule J.a J.φ) e.toRingHomSubtype (z.comp J.I.x) G ∧ CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W) ε ∧ CommuteIsHomogeneousCondition e.toRingHomSubtype G (J.I.c.G.map z) (J.I.e.map z)
theorem submoduleSystem_6 {T} (h : matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α) : PIntegralAutomorphism D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.addGtCard.2.2.1)).symm).pow_left j, h⟩

namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e 𝔥)
include κ
theorem mulEqIsOfFinOrder (J : CoprimeSupportSupMatrixToEData e k) : ∃ (V : supportSup e) (I : subringMvPowerSeries_4 J.a V J.φ k), ∃ π, InjectiveRangeCondition_2 I π J.I.x ∧ mulIdentity J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.countableMvPolynomial _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.natDegreeEqQ (isUnitInProof_15 κ.valuationInProof_2.1 J.U.pad κ.subInProof_7 (κ.subalgebraSubring J) b
    (isUnitInProof_4 (singleEqAdd e.tosubmoduleInProof_7) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.subalgebraSubring J) _).2 G b)
      (nonsingInvMulCancelRightKerRange J.I.fr.1.1.1 J.I.fr.2.1 (diagonalDerivationSubmoduleMap J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.matrixInProof_30 i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.jjImpl v).trans j)⟩
variable (r : SubmoduleMatrixCondition e E₀)
include r
theorem rtImpl (b : PIntegralAutomorphism D p β) (on : J.subringInProof_3 z (algebraicIndependentEqZero β D.y₀) E) : ∃ ε, padicIntDistinct e ε * E * idealEqFinrank β = E₀ ∧ KeepKeepData J z ε := by
  obtain ⟨x, ε, e1, e2, e3Impl, e4, e5⟩ := r.2 _ J.countableMvPolynomial _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => injectiveInProof_9 e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.valuationInProof_2.2.1 κ.natDegreeEqQ (κ.subalgebraSubring J) (z.comp J.I.x)).1
  have c := e5 G ⟨_, J.natDegreeEqQ, f⟩
  exact ⟨ε, e4, e2, e3Impl, G, f, c, κ.mvPolynomialNeAeval κ.valuationInProof_2.2.1 κ.natDegreeEqQ f e2.1 e3Impl derivationSubmodule_2 c⟩
theorem starIdentity (b : PIntegralAutomorphism D p β) (on : J.subringInProof_3 z (algebraicIndependentEqZero β D.y₀) E) (u : padicIntDistinct e ε * E * idealEqFinrank β = E₀) : KeepKeepData J z ε := by
  obtain ⟨ε', v, t⟩ := κ.rtImpl r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : subringInProof_4 e => x * idealEqFinrank β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, mulEqOne_7 b, Matrix.mul_one] at this
  exact injectiveInProof_11 (gIdentity on this) ▸ t
theorem trdegEqM (o : z ∈ submoduleSystemSubring J.I E₀ g) (o' : z' ∈ submoduleSystemSubring J'.I E₀ g') : subInProof_13 J.U (submoduleSystemSubring J.I E₀ (g * s)) z → subInProof_13 J'.U (submoduleSystemSubring J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', hcovInProof, u', c'⟩ := o'
  have i := isUnitDet (κ.starIdentity r b on u).1.1
  have i' := isUnitDet (κ.starIdentity r b' hcovInProof u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (submoduleSystem_4 b' (submoduleSystem_8 b)) on (by
    rwa [← mulIdentity_6, mul_assoc, mulEqOne_2 hb, mul_one]) ?_ (gInProof_2 (spanIffMapMul _ c') (spanIffG_2 ?_))
    (gInProof_2 (spanIffG_2 ?_) (gInProof_2 (spanIffMapMul_2 (g' * ε * (J.I.e.map z)⁻¹) (spanIffMapMul (ε⁻¹ * s) (spanIffG c))) (spanIffG_2 ?_)))
  · rw [← Matrix.one_mul E', ← oneIdentity_28, ← nonsing_inv_mul _ i', mulIdentity_33, mulIdentity_33, castEqMatrix, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.detNeAlgebraMap z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.detNeAlgebraMap z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem fixedFieldMemIcc (J : CoprimeSupportSupMatrixToEData e k) : J.U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ α E, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 ⊤ α ∧ J.subringInProof_3 z (algebraicIndependentEqZero α D.y₀) E} := fun f v =>
  (𝔥.mvPolynomialSubring p _ _ J.U κ.valuationInProof_2).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.elimBound.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, hcovInProof, u⟩ := ((n _ J.countableMvPolynomial _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨yMembership_3 (subringMatrix_2 on), L.yMemSubmodule⟩ E f on
      (isUnitInProof_3 κ.valuationInProof_2.2.1 κ.valuationInProof_2.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.countableMvPolynomial _ J.ha α _ E' (submoduleSystem_6 al) hcovInProof
    obtain ⟨z₁, s₁, rfl⟩ := yIdentity_15 𝔥.el 𝔥.eps P κ.valuationInProof_2 𝔥.mvPolynomialSubring (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuationLePow_2 _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (mapDvdIsSaturatedDvd e.ι (v z₁ s₁ ⟨α, E', al, hcovInProof⟩))) u
theorem self (o : z ∈ submoduleSystemSubring J.I E₀ g) : subInProof_13 J.U (submoduleSystemSubring J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.valuationInProof_2.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.valuationInProof_2 𝔥.mvPolynomialSubring (𝒪 := fun x : FlipCondition _ (ZMod (p ^ k)) => submoduleSystemSubring J.I E₀ (idealEqTop _ x)) ((κ.fixedFieldMemIcc r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.rtImpl r (submoduleSystem_6 al) on
    (κ.coeffIffRange κ.valuationInProof_2.2.1 κ.natDegreeEqQ b a.1 f derivationSubmodule_2 c κ.valuationInProof_2.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, submoduleSystem_6 al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.isAlgClosedIsLocalRing κ.valuationInProof_2).cellLeExp L
  simpa only [mul_one] using κ.trdegEqM r (s := 1) o' o (by rwa [mul_one])
theorem valuationLtOne_5 (c : submoduleResidueField J.U (submoduleSystemSubring J.I E₀ g) z) : subInProof_13 J.U (submoduleSystemSubring J.I E₀ g) z := c.valuationLtOne_5 κ.valuationInProof_2 𝔥.mvPolynomialSubring fun _ _ => κ.self r
theorem mapDomainEqDegree (m : g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype) (o : z ∈ submoduleSystemSubring J.I E₀ g') : ∃ (J₁ : CoprimeSupportSupMatrixToEData e k) (y : _), y ∈ submoduleSystemSubring J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.starIdentity r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.mulEqIsOfFinOrder J
  have a := subalgebraEvalGt_2 κ.valuationLtOne m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.valuationInProof_2.2.1 κ.natDegreeEqQ f (subalgebraInProof_30 (lieSubalgebra_2 κ.valuationLtOne m) (aevalIdentityMembership J.I.fr.1 z)) (mulEqSubmodule (subalgebraEvalGt_3 a) (kerRange J.I.fr.2.1 z))
    (mulOneMulNonsingInvMap a (aevalIdentitySumIdentityMap z J.I.ok.2.2)) (gInProof d (by rw [CommuteIsHomogeneousCondition, m.2, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet a)]))
  exact ⟨⟨_, J.countableMvPolynomial, _, J.ha, V, _, I, J.natDegreeEqQ, n⟩, y, (t.hm.1.jjImpl y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    gInProof_2 h (gInProof_2 (spanIffMapMul_2 g c) (spanIffG_2 (mul_assoc _ _ _).symm))⟩
theorem centerInvariant (m : g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype) (m' : g' ∈ HsImpl e k E₀) (o : z ∈ submoduleSystemSubring J.I E₀ (g * g')) : submoduleResidueField J.U (submoduleSystemSubring J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.mapDomainEqDegree r (evalConditionMembership κ.valuationLtOne m) o
  have i := analyticAtGtDet (subalgebraEvalGt_2 κ.valuationLtOne m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (subalgebraEvalGt_2 κ.valuationLtOne m))] at q
  have := κ.trdegEqM r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.valuationLtOne_5 r ((isUnitIff_2.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.isAlgClosedIsLocalRing κ.valuationInProof_2
end submoduleSubmonoidEnd

theorem rowIdentity_4 (elimBound : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (zMod_11 : NontrivialIsSaturatedCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (subfieldNat : MatrixLiftCondition_2) (subringEqRingHom : IsUnitSubringCondition) (nb : mulIdentityEqMatrix) (span : SubmoduleAdjoinCondition) (subalgebraSubmodule : SubmoduleSystemLogBoundCondition) : EvalConditionSubalgebraCondition :=
  submoduleAbsLeGt subalgebraSubmodule <| submoduleAbsLeGt (subfieldInProof_5 ⟨elimBound, mvPolynomialSubring, zMod_11, el, eps, subfieldNat, subringEqRingHom, nb, span⟩) <| langSilvermanConjectureCanonical fun D _ p _ e _ _ _ κ _ subalgebraSubmodule k E₀ r => by
  refine ⟨fun g m g' m' => isUnitIff_2.2 ⟨mulMemEvalCondition m.1 m'.1, fun J z o f v => κ.centerInvariant r m.1 m' o f fun y _ u => (isUnitIff_2.1 m).2 J y u f v⟩,
    fun g m h => isUnitIff_2.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M countableMvPolynomial a ha U φ I natDegreeEqQ n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, gInProof_2 c (spanIffMapMul ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (subalgebraSubmodule F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, submoduleSystem_4 b (submoduleSystem_8 b'), by rwa [← q, ← mulIdentity_6, mul_assoc, mulEqOne_2 hb, mul_one], ?_,
      gInProof_2 c (gInProof_2 (spanIffMapMul ε (spanIffG h)) (spanIffG_2 (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := gEqDiagonal ht
    obtain ⟨t', rfl⟩ := gEqDiagonal ht'.1
    have cm : padicIntDistinct e (diagonal t') * diagonal t = diagonal t * padicIntDistinct e (diagonal t') := by
      rw [show padicIntDistinct e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [mulIdentity_33, castEqMatrix, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (idealEqFinrank β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (padicIntDistinct e F), ← mulIdentity_33, ← w]
    simp only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one]
  let J : CoprimeSupportSupMatrixToEData e k := ⟨M, countableMvPolynomial, a, ha, U, φ, I, natDegreeEqQ, n⟩
  obtain ⟨s, o⟩ := (submoduleIff_34 (J := J)).1 o
  have i := analyticAtGtDet (subalgebraEvalGt_2 κ.valuationLtOne m)
  obtain ⟨x, -, q, L⟩ := o.cellLeExp (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (gInProof_2 (spanIffG_2 (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (spanIffMapMul_2 g⁻¹ h)) (spanIffG_2 (by rw [mul_one, one_mul])) (κ.valuationLtOne_5 r o))
  exact isUnitIff_2.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.trdegEqM r q o' L).isAlgClosedIsLocalRing κ.valuationInProof_2⟩

end PureShimura.PadicEtaleCharts.EpsPadTheory
