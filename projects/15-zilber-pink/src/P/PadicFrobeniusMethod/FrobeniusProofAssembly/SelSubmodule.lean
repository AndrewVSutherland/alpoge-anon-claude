import P.PadicFrobeniusMethod.WeightSupportedMatrices.Subgroup
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringNat
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 (submoduleSubmonoidEnd idealSpan_5 nilCons idealBound_4 factorialMemIdeal phiReplace existsMatrixLift)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p M N L L' : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {y y' z z' : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ}
  {u u' v v' κ : FlipCondition D.n (expAevalIdentity p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : EtaleCoordinates e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : submoduleSubmonoidEnd p e.H e.μ ⊤) (T : subgroupInProof u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : TwoFamGenSymData e e.v.σ τ')
include G
include h3
variable (fn : YUCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (c : M.Coprime p) {a a' b b' : EtaleCoordinates e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : subgroupInProof u τ' ι) (T' : subgroupInProof u' τ' ι') (hExistsSingleMembership_2 : κ ∈ existsSingle D p 3)
include fn matrixInProof_26
include c T T' hExistsSingleMembership_2
omit h3 G fn matrixInProof_26 c T T' hExistsSingleMembership_2
theorem selSubmodule_2 (fn : YUCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (elimBound : SubringCountableCondition) (psImpl : PrimeLiftCondition) (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (grp : MvPolynomialTopCondition_7) (selGrp : MvPolynomialTopCondition_18) :
    MvPolynomialTopCondition_75 := fun D 𝒞 g selImpl => by
  obtain ⟨c1, -, K⟩ := submoduleInProof_18.matrixSubring ty nat idealIdentity _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g selImpl
  obtain ⟨c3Impl, -, selGrp⟩ := selGrp D 𝒞 g selImpl
  refine ⟨c1 + c2 + c3Impl + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, k1Impl, k2Impl, k3⟩, ⟨k', k4, k5, k6⟩, st⟩ countablePolynomial countableAlgebraicNumbers => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace selGrp := fun P => (selGrp p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)
  have h3 := K.hp.2
  simp only [pow_one] at selGrp
  obtain ⟨τ', G⟩ := (powEqAlgebraMap h3 fn grp).1
  have bij := (elimBound.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, toLocMvPowerSeries psImpl bij 𝔞.ok⟩, rfl, rfl, ⟨_, subalgebraMembership_2 (.inr rfl) k1Impl, kerRange k2Impl e.σ.toRingHom,
    ?_⟩, ⟨_, subalgebraMembership_2 (.inr rfl) k4, kerRange k5 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (selGrp P P' countablePolynomial).2.2.2.2 _ _ k3
    rwa [Matrix.map_mul] at this
  · have := (selGrp Q Q' countableAlgebraicNumbers).2.2.2.2 _ _ k6
    rwa [Matrix.map_mul, succLocEq] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, measureInProof_2, ma', primeWittVector_2, hExistsSingleMembership, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => yMembership_3 (subringMatrix_2 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => yMembership_3 (subringMatrix_2 o.1))
  obtain ⟨b, ι, T⟩ := existsEtaleCoordinatesSubgroup h3 G (c.pow_left 2) measureInProof_2 m
  obtain ⟨b', ι', T'⟩ := existsEtaleCoordinatesSubgroup h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, j1Impl, t1⟩ := mvPowerSeriesIdentity_16 G psImpl K T m primeWittVector_2 t
  obtain ⟨Q₂, a2, j2Impl, t2⟩ := mvPowerSeriesIdentity_16 G psImpl K T' m' hExistsSingleMembership t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := integralBound psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  rw [succLocEq, ← ofRealIdentity_4 _ (powIdentity_84 q N)] at t2
  have ψ' := toRingHomInProof_3 h3 G fn matrixInProof_26 (c.pow_left 2) T T' (mulMemExistsSingle hExistsSingleMembership (existsSingleMembership h3 primeWittVector_2)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.idealSpan_4 K r.ringHomDFunLike.1 fun φ => idealSpan_5 s (ty φ) (idealBound_4 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, ofRealIdentity_4 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.toRingHomSubtype), Matrix.map_mul (f := MvPowerSeries.map e.toRingHomSubtype),
    evalIff_3 (analyticAtGtDet z), succMatrixEq q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((selGrp P P' countablePolynomial).1 _ _ j1Impl).1 e1, ((selGrp Q Q' countableAlgebraicNumbers).1 _ _ j2Impl).1 e2, T.m.2, T'.m.2, a1 ▸ mulMemExistsSingle m.1 primeWittVector_2,
    a2 ▸ mulMemExistsSingle m'.1 hExistsSingleMembership, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end PureShimura.PadicFrobenius.Y
