import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.RiemannForms.IffMatrix
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.GEqInl
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Additive

theorem MulVecSurjectiveIffIsUnitPosDefTheory.natDegreeNeEval {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ EncArrTopEncData A e} (h : subringInProof_7 A Ω j)
    {φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} (hφ : AllData.CommuteSubmoduleCompletionData φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, mapsToIdentity Ω a' = N *ᵥ mapsToIdentity Ω a →
      j a = AllData.Pt.map A e rfl P → j a' = AllData.Pt.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := ExplicitAbelianVarieties.matrixInProof_277 hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ mapsToIdentity Ω a' = T *ᵥ (N *ᵥ mapsToIdentity Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact AllData.R1Impl.evalIdentityIdentity_2 hφ rfl rfl P

theorem MulVecSurjectiveIffIsUnitPosDefTheory.ofMulIdentity_2 {K : snocLast} (A : OverSpecGrpGaloisData K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : AllData.Pt A i) (f : A.X ⟶ A.X) : (AllData.Pt.map A ψ h P).hom ≫ f = (AllData.Pt.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (AllData.specInProof_8 ψ h) P.hom f

theorem MulVecSurjectiveIffIsUnitPosDefTheory.vanishingIdealIff {K : snocLast} {A : OverSpecGrpGaloisData K} (f : A.X ⟶ A.X) (φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus A) (h : ∀ P, (φ P).xIdentity_2 = P.xIdentity_2 ≫ f.left) : AllData.CommuteSubmoduleCompletionData φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition := by
  intro K _ A m c s f hf
  have add : ∀ P P' : MatrixMvPolynomialMatrixZeroLocus A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => MulVecSurjectiveIffIsUnitPosDefTheory.ofMulIdentity_2 (avImpl A) (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (MulVecSurjectiveIffIsUnitPosDefTheory.ofMulIdentity_2 (avImpl A) (i := RingHom.id K) (algebraMap K AlgebraicNumbers) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := MulVecSurjectiveIffIsUnitPosDefTheory.natDegreeNeEval s.emb.tr (MulVecSurjectiveIffIsUnitPosDefTheory.vanishingIdealIff (A := avImpl A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, mapsToIdentity s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := MulVecSurjectiveIffIsUnitPosDefTheory.gEqInl s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ mapsToIdentity s.X.Ω a)
  rw [← h']
  exact (s.emb.grImpl.2 a' _).2 (hN a a' P h' ((s.emb.grImpl.2 a P).1 h))
end CanonicalHeights.P
