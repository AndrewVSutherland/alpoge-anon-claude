module
public import P.EllipticGaloisImages.LargeImageFrames.AlgebraicClosureZMod
public import P.EllipticGaloisImages.LargeImageFrames.FIdentity
public import P.EllipticGaloisImages.LargeImageFrames.PowIdentity
public import P.EllipticGaloisImages.LargeImageFrames.RangeDistinct

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem weierstrassCurveAffine_12 {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem weierstrassCurveAffine_11 {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem xRepDistinct_6 (hVC : WeierstrassCurveVariableChange) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact hVC L A C

private theorem jInvIdentity_4 {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    jInv E = E.j := by
  rw [WeierstrassCurve.j_eq, jInv, div_eq_inv_mul]

private theorem jInvIdentity_2 {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    jInv (E.map f) = f (jInv E) := by
  simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem zModIdentity_151 (hVC : WeierstrassCurveVariableChange) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv V) = jInv W) (hMulLeAdd : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728)
    {eVImpl : (Fin 2 → ZMod p) →+ AlgebraMapCarrier V} (heVImpl : InjectiveRangeCondition V p eVImpl) :
    ∃ (eW : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (heW : InjectiveRangeCondition W p eW)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((algebraicClosureZMod_2 heVImpl).comp ρ).range.relIndex (algebraicClosureZMod_2 heVImpl).range ≤ finrank K F ∧
        ∀ σ, algebraicClosureZMod_2 heVImpl (ρ σ) = algebraicClosureZMod_2 heW σ ∨ algebraicClosureZMod_2 heVImpl (ρ σ) = -algebraicClosureZMod_2 heW σ := by
  obtain ⟨ι, ρ, hAlgebraMapNeRoot_3, hOneBound_25, hρ⟩ := rangeDistinct K F
  have hBaseChangeDistinct : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have hWInclusion : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have hJInvIdentity_6 : jInv (V.baseChange (AlgebraicClosure F)) = jInv (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, jInvIdentity_2, jInvIdentity_2, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hBaseChangeDistinct⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hWInclusion⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← jInvIdentity_4, ← jInvIdentity_4, hJInvIdentity_6])
  obtain ⟨ψ, hψ⟩ := xRepDistinct_6 hVC hC
  let baseChangeAlgebraicClosure_2 : AlgebraMapCarrier V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have hInjectiveEqWeierstrassCurve_2 : Function.Injective baseChangeAlgebraicClosure_2 := WeierstrassCurve.Affine.Point.map_injective _
  have hSurjectiveIdentity_4 : Function.Surjective baseChangeAlgebraicClosure_2 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [baseChangeAlgebraicClosure_2]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact weierstrassCurveAffine_11 _ (fun x ↦ by simp) Q⟩
  let eW : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W := ψ.symm.toAddMonoidHom.comp (baseChangeAlgebraicClosure_2.comp eVImpl)
  have heW : InjectiveRangeCondition W p eW := by
    refine ⟨ψ.symm.injective.comp (hInjectiveEqWeierstrassCurve_2.comp heVImpl.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := hSurjectiveIdentity_4 (ψ T)
    have hQp : p • Q = 0 := hInjectiveEqWeierstrassCurve_2 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := heVImpl.2 Q hQp
    exact ⟨v, by simp [eW, hQ]⟩
  refine ⟨eW, heW, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (algebraicClosureZMod_2 heVImpl).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hOneBound_25) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hjW : jInv (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (jInv W) :=
    jInvIdentity_2 W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ hMulLeAdd <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← hjW, ← hJInvIdentity_6, jInv, h, map_zero]; simp
  have hValueNeZero_19 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← hjW, ← hJInvIdentity_6, jInv, map_ofNat, div_eq_iff hBaseChangeDistinct]
      linear_combination -hrel
  have bijOnInProof_6 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have hTIdentity : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have hLocGt_2 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← hTIdentity, WeierstrassCurve.map_variableChange, hC, hLocGt_2]
    exact powIdentity_314 hc₄ hValueNeZero_19 hC hC'
  let hKEquiv : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, baseChangeAlgebraicClosure_2 (pointsAlgebraicClosure V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (hKEquiv σ) (baseChangeAlgebraicClosure_2 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (hKEquiv σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (hAlgebraMapNeRoot_3 σ)
    simp only [baseChangeAlgebraicClosure_2, pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, pointsAlgebraicClosure W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (hKEquiv σ) R) ∨
      pointsAlgebraicClosure W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (hKEquiv σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := bijOnInProof_6 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (hKEquiv σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have hgSImpl : pointsAlgebraicClosure W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine pIdentity_37 hgSImpl hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, weierstrassCurveAffine_12] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have minimalPeriodInProof : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [weierstrassCurveAffine_12]
    refine mul_left_cancel₀ minimalPeriodInProof ?_
    simp only [hKEquiv, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, pointsAlgebraicClosure W σ (eW v) = eW ((algebraicClosureZMod_2 heVImpl (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      pointsAlgebraicClosure W σ (eW v) = -eW ((algebraicClosureZMod_2 heVImpl (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : eW ((algebraicClosureZMod_2 heVImpl (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (hKEquiv σ) (baseChangeAlgebraicClosure_2 (eVImpl v))) := by
      simp only [eW, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← matrixIdentity_318, hA]
    rw [h]
    exact hB σ (baseChangeAlgebraicClosure_2 (eVImpl v))
  rcases fIdentity_38 ((pointsAlgebraicClosure W σ).comp eW)
      (eW.comp (Matrix.mulVecLin (algebraicClosureZMod_2 heVImpl (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (gIdentity_19 heW fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [gIdentity_19 heW (g := -algebraicClosureZMod_2 heVImpl (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end Corollaries.LargeModPImage
