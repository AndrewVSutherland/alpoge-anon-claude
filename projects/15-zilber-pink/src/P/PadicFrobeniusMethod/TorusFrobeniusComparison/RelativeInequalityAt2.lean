import P.PadicFrobeniusMethod.TorusFrobeniusComparison.EpsMemSpanSingleton
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.EpsPadTheory
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt IsLocalRing
open Ideal (mem_span_singleton)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)

theorem subalgebraInProof_186 : CharZeroLieRingCondition fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], IsRegularIsAdicCompleteCondition p A → ChevalleyGroups.TwoFamGenSymData H A := fun _ _ H s =>
  ⟨(isKillingDistinct H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.valuationLtOne le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (isUnitInProof_2 P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : FlipCondition n W}
theorem mulMemEvalCondition (h : g ∈ EvalCondition_2 H μ σ) (h' : g' ∈ EvalCondition_2 H μ σ) : g * g' ∈ EvalCondition_2 H μ σ := ⟨mul_mem h.1 h'.1, by rw [Matrix.map_mul, h.2, h'.2]⟩
theorem subalgebraInProof_30 (h : SubalgebraSubringCondition H g) (h' : SubalgebraSubringCondition H g') : SubalgebraSubringCondition H (g * g') :=
  ⟨(addMemIsUnitNonsingInvIff (coeffGt h.1) (coeffGt h'.1)).1, fun F _ f => by rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem aevalIdentityMembership (h : SubalgebraSubringCondition H g) (z : W →+* A) : SubalgebraSubringCondition H (g.map z) := ⟨(aevalIdentity_7 (coeffGt h.1) z).1, fun F _ f => h.2 F (f.comp z)⟩
variable (γ : ChevalleyGroups.TwoFamGenSymData H W) (h : g ∈ EvalCondition_2 H μ σ)
include γ h
theorem subalgebraEvalGt_2 : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g := ⟨γ.lieInProof_4 h.1, fun i j => not_imp_comm.1 ((γ.submoduleBound_2 h.1).2 i j)⟩
theorem evalConditionMembership : g⁻¹ ∈ EvalCondition_2 H μ σ := let ⟨_, a, e, _⟩ := γ.mulEqOne h.1
  ⟨inv_eq_right_inv e ▸ a, by rw [evalIff_3 (analyticAtGtDet (subalgebraEvalGt_2 γ h)), h.2]⟩
theorem lieSubalgebra_2 : SubalgebraSubringCondition H g := ⟨γ.lieInProof_4 h.1, fun _ _ f => ChevalleyGroups.mapMatrixMemTop f γ.two (ChevalleyGroups.biSupMonoComapLe le_top h.1)⟩
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D 𝒞 p)
def HoldsForSomeConstAt {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (_ : SubgroupTopCondition_2 Q) : Prop := ∃ c, Q e c
structure filterInProof_5 : Prop where
  elimBound : SubringCountableCondition
  mvPolynomialSubring : ProdSymCondition
  zMod_11 : NontrivialIsSaturatedCondition
  el : IdealIsAdicCompleteCondition
  eps : EtaleIsNoetherianRingCondition
  subfieldNat : MatrixLiftCondition_2
  subringEqRingHom : IsUnitSubringCondition
  nb : mulIdentityEqMatrix
  span : SubmoduleAdjoinCondition
structure submoduleSubmonoidEnd (𝔥 : filterInProof_5) : Prop where
  h3 : 3 < p
  valuationLtOne : ChevalleyGroups.TwoFamGenSymData e.H e.W
  fb : HoldsForSomeConstAt e (toE (toP PureShimura.FrobeniusLifts.starIdentity_3))
  subfieldNat : HoldsForSomeConstAt e 𝔥.subfieldNat
  subringEqRingHom : HoldsForSomeConstAt e (toE (toP 𝔥.subringEqRingHom))
  nb : HoldsForSomeConstAt e 𝔥.nb
  span : HoldsForSomeConstAt e 𝔥.span
theorem subfieldInProof_5 (𝔥 : filterInProof_5) : SubgroupTopCondition_2 fun e _ => submoduleSubmonoidEnd e 𝔥 :=
  submoduleAbsLeGt (toE (toP subalgebraInProof_186)) <| submoduleAbsLeGt (toE (toP PureShimura.FrobeniusLifts.starIdentity_3)) <| submoduleAbsLeGt 𝔥.subfieldNat <| submoduleAbsLeGt (toE (toP 𝔥.subringEqRingHom)) <| submoduleAbsLeGt 𝔥.nb <| submoduleAbsLeGt 𝔥.span <|
    langSilvermanConjectureCanonical fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.elimBound.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩
structure CoprimeSupportSupMatrixToEData (k : ℕ) where
  M : ℕ
  countableMvPolynomial : M.Coprime p
  a : MvPolynomialTotalDegreeCondition e (3 * M)
  ha : a ∈ e.𝒜 (3 * M)
  U : supportSup e
  φ : a.R →+* a.R
  I : subringMvPowerSeries_4 a U φ k
  natDegreeEqQ : matrixInProof_3.Lift a φ
  nb : mulIdentity a U I.x
variable {e} {k : ℕ} {J J' : CoprimeSupportSupMatrixToEData e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {E E' E₀ : subringInProof_4 e}
  {g g' c h s : submoduleSystemCoprime e} {𝔥 : filterInProof_5}
abbrev CoprimeSupportSupMatrixToEData.subringInProof_3 (J : CoprimeSupportSupMatrixToEData e k) (z : J.U.S →+* e.W) := J.a.subringInProof_3 ((e.ι.comp z).comp J.I.x)
theorem CoprimeSupportSupMatrixToEData.detNeAlgebraMap (J : CoprimeSupportSupMatrixToEData e k) (z : J.U.S →+* e.W) : IsUnit (J.I.e.map z).det := isUnitDet (aevalIdentityMembership J.I.fr.1 z).1.1
theorem injectiveInProof_11 (u : padicIntDistinct e g = padicIntDistinct e g') : g = g' := Matrix.map_injective (Subtype.val_injective.comp (injectiveInProof_9 e.toLoc)) u
theorem oneIdentity_28 : padicIntDistinct e (1 : submoduleSystemCoprime e) = 1 := map_one (e.w.V.subtype.comp e.ι).mapMatrix
theorem submoduleSystem_4 : PIntegralAutomorphism D p α → PIntegralAutomorphism D p β → PIntegralAutomorphism D p (α * β) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul_left c, mulApplyOfRealAdd b d⟩
theorem submoduleSystem_8 : PIntegralAutomorphism D p α → PIntegralAutomorphism D p α⁻¹ := fun ⟨_, a, b⟩ => ⟨_, a, addIff b⟩
theorem submoduleSystem_12 (h : DenEqvCondition D D 1 α) : PIntegralAutomorphism D p α := ⟨1, Nat.coprime_one_left p, h⟩
theorem submoduleIff_34 : z ∈ submoduleInProof J.I E₀ ↔ z ∈ J.U.mvPowerSeries_2 ∧ submoduleResidueField J.U (submoduleSystemSubring J.I E₀ 1) z :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left ⟨fun h z _ o => h z o, fun h z o => h z o.1 o⟩)
theorem isUnitIff_2 : g ∈ HsImpl e k E₀ ↔ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype ∧ ∀ J : CoprimeSupportSupMatrixToEData e k, ∀ z ∈ submoduleSystemSubring J.I E₀ g, submoduleResidueField J.U (submoduleSystemSubring J.I E₀ 1) z :=
  and_congr_right' ⟨fun h J _ o => (submoduleIff_34.1 (h _ J.countableMvPolynomial _ J.ha _ _ J.I J.natDegreeEqQ J.nb o)).2, fun h M c a m U φ I l n z o =>
    (submoduleIff_34 (J := ⟨M, c, a, m, U, φ, I, l, n⟩)).2 ⟨o.1, h ⟨M, c, a, m, U, φ, I, l, n⟩ z o⟩⟩

namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem valuationInProof_2 : valuationSubringInProof_5 p e.W := valuationSubringInProof_3 𝔥.elimBound e.toLoc
theorem natDegreeEqQ : Lift p e.toRingHomSubtype := (𝔥.elimBound.2 p e.toLoc).2.2.2.1
theorem subInProof_7 : p ≠ 2 := by have := κ.h3; omega
theorem subalgebraSubring (J : CoprimeSupportSupMatrixToEData e k) : (e.subMemSubmodule J.a J.φ).SubringLamCondition p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.subfieldNat; ((h _ _ J.ha).2 _ J.natDegreeEqQ).1
variable (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : HasDerivAtCondition e.s.N e.s.m R} (o : a.SubringLamCondition p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, repEqZero p e.H a φ x G) ∧ ∀ G, repEqZero p e.H a φ x G → submoduleInProof_38 p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : FlipCondition e.s.N A} (b : repEqZero p e.H (e.subMemSubmodule J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε)
  (t : InjInjectivePadicValNatData p e.H e.μ k G') (o : CommuteIsHomogeneousCondition φ G G' ε)
include b u f t o
theorem mvPolynomialNeAeval : CommuteIsHomogeneousCondition φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.subringEqRingHom
  gIdentity_9 κ.valuationInProof_2.1 P κ.subInProof_7 (κ.subalgebraSubring J) J.I b ((((h _ _ _ (κ.subalgebraSubring J) _ rfl _ J.U κ.valuationInProof_2 κ.natDegreeEqQ).2 k J.I).2 A φ v G P l b).1 (nonsingInvMulCancelRightKerRange u f (diagonalDerivationSubmoduleMap t) o))
theorem coeffIffRange (q : (idealValuationSubring p A).IsPrime) : ∃ x : FlipCondition _ (ZMod (p ^ k)), affineHeightIdeal p k (J.I.e.map v) (idealEqTop A x * ε) :=
  (distIdentity_6 κ.valuationInProof_2.1 P l (singleEqAdd e.tosubmoduleInProof_7) q t (aevalIdentitySumIdentityMap v J.I.ok.2.2) (mulEqSubmodule (kerRange J.I.fr.2.1 v) (insertDistinct f (isUnitDet u)))
    (gInProof (mulNonsingInvCancelRightMulAssoc u o) (κ.mvPolynomialNeAeval P l b u f t o))).imp fun _ h =>
      gInProof_2 (spanIffG_2 (nonsing_inv_mul_cancel_right _ _ (isUnitDet u)).symm) (spanIffMapMul ε h)
omit P l b u f t o

theorem trans (s : z ∈ J.U.mvPowerSeries_2) (s' : z' ∈ J'.U.mvPowerSeries_2) (hβ : PIntegralAutomorphism D p β) (on : J.subringInProof_3 z y E) (hcovInProof : J'.subringInProof_3 z' (algebraicIndependentEqZero β y) E')
    (hc : E' * idealEqFinrank β = padicIntDistinct e c * E) (hh : affineHeightIdeal p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : affineHeightIdeal p k (h * g) g')
    (L : subInProof_13 J.U (submoduleSystemSubring J.I E₀ g) z) : subInProof_13 J'.U (submoduleSystemSubring J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, matrixInProof_23⟩ := κ.subfieldNat
  obtain ⟨_, cn⟩ := κ.subringEqRingHom
  obtain ⟨M, countableMvPolynomial, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, zilberPinkConjectureEqToL, hRowIdentityIdentity, t1, t2, hPad_3, hPad_2, rfl, rfl, hBoxIdentity⟩ :=
    (sp _ J.countableMvPolynomial _ J.ha _ J'.countableMvPolynomial _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on hcovInProof 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.subringInProof_3 (v.comp x) y E := fun v j => b.ex _ _ _ _ hBoxIdentity fun r d => by
    obtain ⟨t, u⟩ := ((n M countableMvPolynomial b hb).1 r d).2 T.S T.j x T.pad zilberPinkConjectureEqToL
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M countableMvPolynomial b hb _ J.countableMvPolynomial _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (submoduleSystem_12 botLtIdentity) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨primrecGtUnpair, -⟩, f2, -, c2, -⟩ := (sp M countableMvPolynomial b hb _ J'.countableMvPolynomial _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, i1Impl, i2Impl, -⟩ := ((cn _ _ _ (κ.subalgebraSubring J) _ rfl _ J.U κ.valuationInProof_2 κ.natDegreeEqQ).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have natDegreeEqQ := I.ok.1.pad.2
  obtain ⟨⟨ψ, submoduleInProof_684⟩, ok⟩ := matrixInProof_23 _ b hb
  obtain ⟨G₁, hPad⟩ := (κ.ex T.pad natDegreeEqQ (ok ψ submoduleInProof_684).1 x).1
  obtain ⟨G₂, hPadSubalgebraSubring⟩ := (κ.ex T.pad natDegreeEqQ (κ.subalgebraSubring J') (ρ.comp J'.I.x)).1
  replace c1 : CommuteIsHomogeneousCondition I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad natDegreeEqQ ⟨ψ, submoduleInProof_684, hPad⟩ ⟨_, J.natDegreeEqQ, by
    rw [i1Impl, ← hPad_3] at fb; exact fb⟩
  replace c2 : CommuteIsHomogeneousCondition I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad natDegreeEqQ ⟨ψ, submoduleInProof_684, hPad⟩ ⟨_, J'.natDegreeEqQ, by
    rw [← hPad_2] at hPadSubalgebraSubring; exact hPadSubalgebraSubring⟩
  replace primrecGtUnpair : IsUnit (g₂.1.map x) := primrecGtUnpair
  obtain ⟨m, hm⟩ := κ.coeffIffRange T.pad natDegreeEqQ hPadSubalgebraSubring ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 primrecGtUnpair))
    (mulEqSubmodule (mulEqSubmodule I.fr.2.1 f1) (insertDistinct f2 (isUnitDet primrecGtUnpair))) I.ok.2.2 (gInProof (mulNonsingInvCancelRightMulAssoc primrecGtUnpair c2) (gInProof c1 c0)) zilberPinkConjectureEqToL
  have q2Impl := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (isUnitDet primrecGtUnpair)
  rw [mul_assoc I.e, i2Impl] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm q2Impl
  have ev : ∀ v : T.S →+* e.W, affineHeightIdeal p k (J'.I.e.map (v.comp ρ)) (idealEqTop _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := sumIdentity_24 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, matrixMapIntCastEq] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.subringInProof_3 ((e.ι.comp v).comp x) y E → ∃ F F', J.subringInProof_3 (v.comp π) y F ∧ J'.subringInProof_3 (v.comp ρ) (algebraicIndependentEqZero β y) F' ∧
      padicIntDistinct e (q.map v) * (F' * idealEqFinrank β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := subringEqSubtype_2 κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, a4Impl⟩ := subringEqSubtype_2 κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, hPad_3, adjoinIff] at a1
    rw [RingHom.comp_assoc, hPad_2] at a3
    rw [singleIdentity_4, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, a4Impl, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((mulIdentity_33 _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, q2Impl]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ hBoxIdentity
  rw [eIdentity_3 κ.h3 (Dvd.intro _ rfl) a1 on, eIdentity_3 κ.h3 (Dvd.intro _ rfl) a2 hcovInProof, hc, ← Matrix.mul_assoc, ← mulIdentity_33] at a3
  have m1 : affineHeightIdeal p k (idealEqTop _ m) h := by
    have := spanIffMapMul (J.I.e.map (w.comp π))⁻¹ (gInProof_2 (spanIffG (spanIffMapMul c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, injectiveInProof_11 (gIdentity on (a3.trans (by rw [oneIdentity_28, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.detNeAlgebraMap _), mul_nonsing_inv_cancel_right _ _ (J.detNeAlgebraMap _)] at this
  refine push κ.valuationInProof_2 𝔥.mvPolynomialSubring 𝔥.zMod_11 (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨hRowIdentityIdentity, fun _ => rfl⟩ zilberPinkConjectureEqToL ?_ (pull κ.valuationInProof_2 𝔥.mvPolynomialSubring 𝔥.zMod_11 hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, hLamIdentity_9, e₂, c₂⟩
  obtain ⟨y₂, E₃, hBoxIdentity_2⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ hBoxIdentity_2
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ hLamIdentity_9).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp hRowIdentityIdentity).trans s, β * (algebraMapIffMul γ * β₀), F', ε * q.map v, submoduleSystem_4 hβ (submoduleSystem_4 (submoduleSystem_12 (subMembershipAddIff hγ)) b₀), by
    rwa [mulIdentity_6, mulIdentity_6, arithmeticActionMulIdentity], ?_, gInProof_2 (ev v) (gInProof_2 (spanIffMapMul _ m1) (gInProof_2 (spanIffMapMul_2 h (spanIffMapMul _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← castInProof_4, mulIdentity_33, castEqMatrix, castEqMatrix]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact spanIffMapMul _ hg
end submoduleSubmonoidEnd

end PureShimura.PadicEtaleCharts.EpsPadTheory
