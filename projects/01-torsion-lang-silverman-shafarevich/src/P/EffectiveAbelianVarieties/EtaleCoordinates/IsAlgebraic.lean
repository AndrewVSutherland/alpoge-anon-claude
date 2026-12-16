import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Matrix
import P.EffectiveAbelianVarieties.ComplexTori.KerDim
import P.EffectiveAbelianVarieties.EtaleCoordinates.PIdentity

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
  {j' : V (Fin g') →+ EncArrTopEncData B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {π' : ZmultiplesCarrier (Fin g') →+ AllData.MatrixMvPolynomialMatrixZeroLocus B}

theorem KerIsOfFinAddOrderRangeKerData.natDegreeNeEval (h : KerIsOfFinAddOrderRangeKerData A X π) (h' : KerIsOfFinAddOrderRangeKerData B Y π') {φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus B} (k : CommuteSubmoduleCompletionData φ) :
    ∃ ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g'), MatrixCondition_7 X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.analyticAtGtPolynomial
  obtain ⟨j', ⟨rfl, leAddSelf, ⟨k', -⟩, U', t', u', N', hu', inlInr_2, hj'⟩, hπ'⟩ := h'.analyticAtGtPolynomial
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, hJImpl⟩ := subgroupRingAut.existsMatrixDim k ⟨U, t, fun σ => allData_3 _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => allData_3 _ _ _ _ _ σ _ hu'⟩
  replace hJImpl := hJImpl e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := leAddSelf.algebraMapEqAeval
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ mapsToIdentity X.Ω (existsEncArr a))) = Pt.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit inlInr_2), Matrix.one_mul, ← mulVec_mulVec, ← hJImpl, ← hj, ← hπ]
    exact R1Impl.evalIdentityIdentity_2 k rfl rfl _
  choose f hf using fun a => show ∃ b, existsEncArr b = P.symm (T *ᵥ mapsToIdentity X.Ω (existsEncArr a)) by
    obtain ⟨n, n0, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    refine xIdentity_17 (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => PadicAlgClRingAutTheory.injectiveInProof_20 ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => injectiveInProof_3 B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.algebraMapEqAeval
    simp only [addIdentity_71, hf, ← hP₀, map_add, mulVec_add]
  · change mapsToIdentity _ (existsEncArr (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = Pt.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem isAlgebraicInProof_17 {φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus B} (k : CommuteSubmoduleCompletionData φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := dimImp K A
  obtain ⟨b⟩ := dimImp F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨v, hvImpl⟩ := b.exp (e.comp (algebraMap F AlgebraicNumbers))
  obtain ⟨J, hJImpl⟩ := subgroupRingAut.existsMatrixDim k a b
  replace hJImpl := hJImpl e _ _ rfl rfl u v hu hvImpl
  have d := (allData _ _ _ _ _ _ hvImpl).1
  have l := subgroupRingAut.lEqZero (allData _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := pIdentity_3 (isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hJImpl, ← hP, R1Impl.evalIdentityIdentity_2, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, injectiveInProof_3 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => injectiveInProof_3 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (Pt.map A e rfl P)
  rw [← R1Impl.evalIdentityIdentity_2 k rfl rfl, ← hx, hJImpl, ← mulVecLin_apply, l]
  simp

end ThetaConstants.repEqZero

end
