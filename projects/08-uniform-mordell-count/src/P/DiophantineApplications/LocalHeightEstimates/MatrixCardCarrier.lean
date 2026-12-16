module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section NumberFieldCardCarrierCondition_7
variable {F L : Type} [Field F] [Field L]

private lemma evalIdentity_13 (z : PointImpl L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [PointImpl.val]

private lemma sumIdentity_745 (z : PointImpl L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, evalIdentity_13, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← evalIdentity_13 z, ← evalIdentity_13 z]

private lemma matrixSubtypeMem (z : PointImpl L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (hdetImpl : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let VsImpl : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = VsImpl.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = VsImpl.map z.φ := by
    ext c e
    exact evalIdentity_13 z ⟨V c e, hV c e⟩
  have hMatrixGt_4 : (VsImpl.map z.φ).det = z.φ VsImpl.det := (RingHom.map_det z.φ VsImpl).symm
  have hAdjugateIdentity_4 : (VsImpl.map z.φ).adjugate = VsImpl.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ VsImpl).symm
  have hIsUnitEqBy_2 : V.det = (VsImpl.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype VsImpl).symm
  have hAdjugateIdentity_3 : V.adjugate = VsImpl.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype VsImpl).symm
  have hd : z.φ VsImpl.det ≠ 0 := by rwa [hW, hMatrixGt_4] at hdetImpl
  have hd0Impl : (VsImpl.det : L) ≠ 0 := fun h =>
    hd (by rw [show VsImpl.det = 0 from Subtype.ext h, map_zero])
  have hmem : (VsImpl.det : L)⁻¹ ∈ z.A := hinv _ VsImpl.det.2 (by rwa [evalIdentity_13])
  let e : z.A := ⟨(VsImpl.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ VsImpl.det)⁻¹ := by
    have h1 : e * VsImpl.det = 1 := Subtype.ext (by simp [e, hd0Impl])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * VsImpl.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, hIsUnitEqBy_2, hAdjugateIdentity_3, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, evalIdentity_13, map_mul, he, hW, Matrix.inv_def, hMatrixGt_4, hAdjugateIdentity_4, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def basisInProof_15 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma basisIdentity_8 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : basisInProof_15 W hW b = fun a => W a b := by
  ext a
  simp [basisInProof_15, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma basisEqSum {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (basisInProof_15 W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [basisInProof_15, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end NumberFieldCardCarrierCondition_7

theorem matrixCardCarrier_2 : NumberFieldCardCarrierCondition_7 := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz hdetImpl
  classical
  set W : Matrix 𝓑.CardCarrier 𝓑.CardCarrier F := Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun b c => inlIdentity P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have periodPair : ∀ i b,
      inlIdentity P (.inr i) b ∈ z.A ∧ z.val (inlIdentity P (.inr i) b) = valueImpl (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (periodPair _ _).2
  have hinv := matrixSubtypeMem z hz.inv V (fun b c => (periodPair _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨basisInProof_15 W hdetImpl, fun b => basisIdentity_8 W hdetImpl b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [basisEqSum]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := sumIdentity_745 z (fun b => matrixInlIdentity P j a b) (fun b => inlIdentity P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (periodPair i b).1)
    refine ⟨h.1, ?_⟩
    rw [subalgebraOpensDualNumber, h.2, basisEqSum]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (periodPair i b).2

end Corollaries.Curves
