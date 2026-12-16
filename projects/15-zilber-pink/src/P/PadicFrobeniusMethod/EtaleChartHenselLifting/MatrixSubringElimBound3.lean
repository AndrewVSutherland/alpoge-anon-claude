import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Subring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.InstMaxElim
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {A : Type} [CommRing A] {U : supportSup e}
theorem matrixSubring (w : SubringCountableCondition) : X.ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) X.submoduleSubmonoidEnd := X.matrixSubring PureShimura.FrobeniusLifts.instMaxMinpolyIdentity PureShimura.FrobeniusLifts.onePosMinpolyIdentity PureShimura.FrobeniusLifts.instMaxElim PureShimura.FrobeniusLifts.instMaxValuationBound w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem matrixSubringElimBound_3 (elimBound : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (toAffinePoint : PrimeMatrixCondition) (eps : EtaleIsNoetherianRingCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (e3Impl : IsHausdorffCondition) (inc : MvPolynomialTopCondition_84) (subringEqRingHom : MvPolynomialTopCondition_16) (valuationSubringInProof_39 : MvPolynomialTopCondition_137) : MvPolynomialTopCondition_19 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  ((matrixSubring elimBound).depGt ((X.mvPolynomialMono inc).depGt ((X.mvPolynomialMono subringEqRingHom).depGt (X.mvPolynomialMono valuationSubringInProof_39)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, subringEqRingHom⟩, _, valuationSubringInProof_39⟩ M countableMvPolynomial a ha => by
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
    exact valuationSubringInProof_39 _ _ _ ok _ rfl _ U w κ.liftInProof I k (withLpEqStar ha κ e1 inc l I))
end PureShimura.PadicEtaleCharts.N
