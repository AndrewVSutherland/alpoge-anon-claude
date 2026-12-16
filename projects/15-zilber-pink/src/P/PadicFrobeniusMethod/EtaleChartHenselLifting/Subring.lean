import P.PadicFrobeniusMethod.FrobeniusLiftConnections.EpsIsHausdorff
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocIsPrincipalOfFG

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {A : Type} [CommRing A] {U : supportSup e}

def subringInProof_43 (a : MvPolynomialTotalDegreeCondition e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem freeAlgebraLePow {z} (h : z ∈ U.mvPowerSeries_2) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem subfieldInProof_5 (w : SubringCountableCondition) : X.subringInProof_10 X.submoduleSubmonoidEnd := X.subfieldInProof_5 PureShimura.FrobeniusLifts.idealSpan_4 PureShimura.FrobeniusLifts.contDiffAtEqFderiv_2 PureShimura.FrobeniusLifts.idealIdentity PureShimura.FrobeniusLifts.starIdentity_3 w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem chartAtEqFderiv (h : IsHausdorff (idealValuationSubring p A) A) (x : a.R →+* A) (δ : KillKillData A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; (PureShimura.FrobeniusLifts.valuationBound_17 (submoduleInProof_18.phiReplace e ha l)).differentialEqAevalAeval pm δ f
theorem coeffEqF (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : KillKillData U.S) : δ (x c) = 0 :=
  (chartAtEqFderiv ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem subringInProof_91 {n ε z} (h : affineHeightIdeal U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.subringInProof_3 (y.comp x) s E) : ∃ s E, a.subringInProof_3 (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (coeffEqF ha x k)).trans (j ▸ (h.at u (coeffEqF ha x k)).symm)
theorem withLpEqStar (κ : X.submoduleSubmonoidEnd e) (e1 : ProdSymCondition) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : FlipCondition _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.IsUnitCondition e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring F) → SubalgebraSubringCondition e.H g) {φ k} (l : matrixInProof_3.Lift a φ)
    (I : subringMvPowerSeries_4 a U φ k) (u) (euImpl : I.c.G = derivationSubmodule p e.H e.μ U.S * u) : SubalgebraSubringCondition e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := gIdentity_3 U.pad.1 (euImpl.symm.trans e')
  obtain ⟨i1Impl, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨maxMatrix, y1Impl⟩ := κ.subalgebraIdeal ha (κ.pderivEqTotalDegree U.pad) t.1 (X.submoduleNilCons t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, prodEqMul⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (valuationSubringInProof_3 κ.elimBound _)).2.2.1 𝔪 m1
  have evalInProof : ∀ {A : Type} [CommRing A], IsRegularIsAdicCompleteCondition p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (evalInProof κ.pW) (aevalIdentity_7 maxMatrix z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : FlipCondition _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.maximalIdealEqIdeal.ge (idealBound z pm (y1Impl i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have valuationEqOne_8 := inc _ _ (evalInProof κ.pW) (aevalIdentity_7 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.matrixInProof_50.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', hSubEqGam⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (i1Impl.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.mvPolynomialIsHomogeneous.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [euImpl, Matrix.map_mul, derivationSubmoduleIdentity] at v
    have t : e.H.finrankEqSubmodule e.μ (Units.mk0 _ p0) * derivationSubmodule p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, derivationSubmodule, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.finrankEqSubmodule e.μ (Units.mk0 _ p0) ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := ChevalleyGroups.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (i1Impl.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, hSubEqGam, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (evalInProof U.pad) r).map (mk (RingHom.ker f))) (aevalIdentity_7 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.maximalIdealEqIdeal.ge (prodEqMul v))) (valuationEqOne_8.2 _ (residue _))).2 F f.kerLift
omit ha

theorem subgroupEquivEval (elimBound : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (toAffinePoint : PrimeMatrixCondition) (eps : EtaleIsNoetherianRingCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (e3Impl : IsHausdorffCondition) (inc : SubalgebraForAllDataCondition_2) (subringEqRingHom : IsUnitSubringCondition) (valuationSubringInProof_39 : SubringDerivationSubmoduleCondition) : mulIdentityEqMatrix :=
  ((subfieldInProof_5 elimBound).depGt ((X.laurentPolynomial inc).depGt ((X.laurentPolynomial subringEqRingHom).depGt (X.laurentPolynomial valuationSubringInProof_39)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, subringEqRingHom⟩, _, valuationSubringInProof_39⟩ M countableMvPolynomial a ha => by
  classical
  have w := valuationSubringInProof_3 elimBound e.toLoc
  obtain ⟨-, -, pV, -, bjImpl, -, injectiveIdentity, -⟩ := elimBound.2 p e.toLoc
  obtain ⟨B, y, isSymmOneUnivIdentity, b⟩ := powIdentity_2 (W := e.W) toAffinePoint w.1 ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam
  obtain ⟨n, ε, z, h⟩ := coeffEqSupport w e1 e2 e3Impl B
  have k1Impl : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (idealValuationSubring p A) A → addSubgroupLam A → ∀ c ∈ subringInProof_43 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (comapEqValuation h.1 q v).elim fun i t => ⟨_, (h.at t (coeffEqF ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => k1Impl _ _ x pV.2 isIdempotentElemIffEqZeroOrOne c k, fun A _ j x P q => k1Impl A j x P.2 (nontrivialOfNeNeTop P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.subringInProof_3 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (isSymmOneUnivIdentity i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨mvPolynomialInProof_1018, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact subringInProof_91 ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((isIdempotentElemIffEqZeroOrOne.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.jjImpl v).trans j).trans (freeAlgebraLePow (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, matrixInProof_113⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι mvPolynomialInProof_1018 pV.2
      obtain ⟨i₀, t⟩ := comapEqValuation h.1 isIdempotentElemIffEqZeroOrOne v₀
      have t : ∀ c ∈ subringInProof_43 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (coeffEqF ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ subringInProof_43 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.distIdentity_6 w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.matrixInProof_50.phi _ a ha).1) κ.liftInProof bjImpl.1 h (subringInProof_43 a) (fun _ => coeffEqF ha y)
            (fun c k i => a.aevalMemSubmodule_2.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := injectiveInProof_9 _ (q.trans (t c m))
        refine ((isUnitInProof_3 w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (coeffEqF ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.jjImpl r).symm⟩, fun r' ⟨q, q'⟩ => u _ (matrixInProof_113 _ ⟨q, (h1.jjImpl _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := coeffEqSupport w e1 e2 e3Impl U
    obtain ⟨i, t⟩ := comapEqValuation h.1 (nontrivialOfNeNeTop c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (freeAlgebraLePow (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (coeffEqF ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : MvPolynomialIsHomogeneousCondition B U π := ⟨j, fun i => (congrArg π (isSymmOneUnivIdentity i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) pV.2 (u.map e.ι)
    obtain ⟨r, algebraMapInProof_10, k⟩ := up pV.2 el eps w e1 e3Impl (fun c m => (X.idealBound_8 _ pV.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (injectiveIdentity c).imp fun _ => (X.valuationBound _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using mapDvdIsSaturatedDvd ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, hcovInProof, u'⟩ := e.matrixInProof_50.xInProof_2 M countableMvPolynomial a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (isUnitInProof_2 pV.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp algebraMapInProof_10) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.jjImpl _).trans (freeAlgebraLePow s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ pV.2
    obtain ⟨z', rfl⟩ := k ζ j' (isUnitInProof_2 pV.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.jjImpl _).symm.trans j', hcovInProof, h2.map z'⟩
  · have ok := submoduleInProof_18.phiReplace e ha l
    obtain ⟨I, rfl⟩ := (subringEqRingHom _ _ _ ok _ rfl _ U w κ.liftInProof).1 x nb.1 hu
    exact valuationSubringInProof_39 _ _ _ ok _ rfl _ U w κ.liftInProof I k (withLpEqStar ha κ e1 inc l I)

end PureShimura.PadicEtaleCharts.N
