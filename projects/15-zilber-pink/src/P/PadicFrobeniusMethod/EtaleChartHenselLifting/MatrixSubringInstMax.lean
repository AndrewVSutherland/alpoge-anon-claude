import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CenterInvariant
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N k : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (FlipCondition D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : FlipCondition e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : FlipCondition e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem matrixSubringInstMax_3 (elimBound : SubringCountableCondition) : MvPolynomialTopCondition_156 := fun D 𝒞 g _ => (matrixSubring_2 g.hH.1).instMaxInProof fun c h => ⟨h.1, by
  rintro p _ e rfl l M countableMvPolynomial a m a' m' N κ
  have := (e.matrixInProof_50.phi _ a m).1
  have := a.tendstoGtCompletion
  have := mvPolynomialEqAdjoin a.aevalMemSubmodule_2
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.matrixInProof_50.tg M countableMvPolynomial a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := starRingEndEqPadicAlgCl ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aevalMemSubmodule_2.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := powIdentity_180 (k := k) t
  obtain ⟨z, -, z1Impl, z2Impl, rfl⟩ := (T.pts _ _ c').2 ⟨α, (idealInclusion (logDiscrNonneg countableMvPolynomial) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : MvPolynomialValuationCondition (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp z1Impl.symm, congrArg e.w.V.subtype.comp z2Impl.symm, c2.symm, (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact isUnitIdentity o' t1 t⟩
  have v := @valuationBound_4 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, MvPolynomialValuationCondition (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := polynomialIdentity_2 T ((h.2 p _ mvPolynomialIsHomogeneous l (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)).2 _ _ a.tendstoGtCompletion (Ideal.mem_span_singleton_self _)) m m'
      (MvPowerSeriesSliceCondition.mvPolynomialIdentity_6 (elimBound.2 p e.toLoc).2.1) f fl (mkToLinearMap (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((evalIdentityEqMul s _ (mkToLinearMap (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end PureShimura.PadicEtaleCharts.MatrixDetCondition
