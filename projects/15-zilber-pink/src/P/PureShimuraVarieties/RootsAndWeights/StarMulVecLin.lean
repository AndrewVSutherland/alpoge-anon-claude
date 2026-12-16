import P.PureShimuraVarieties.RootsAndWeights.ProductSubmodules

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Complex PureShimura.L PureShimura.Lie
variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) ℚ} {J : MatrixMvPolynomialCondition n ℝ} {J' : MatrixMvPolynomialCondition m ℝ} {E : dualNumber}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : CoeffConstantZeroCondition n}

theorem mvPolynomialPolynomial_3 (σ : ℂ ≃+* ℂ) (v : MatrixMvPolynomialCondition n ℂ) : σ ∘ (mvPolynomialInProof_5 ℂ α *ᵥ v) = mvPolynomialInProof_5 ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [mvPolynomialInProof_5, mulVec, dotProduct]
theorem mulEqDiagonal (v : MatrixMvPolynomialCondition n ℂ) : star (mvPolynomialInProof_5 ℂ α *ᵥ v) = mvPolynomialInProof_5 ℂ α *ᵥ star v := funext fun i => by simp [mvPolynomialInProof_5, mulVec, dotProduct]
theorem submoduleIdentity_11 {R : Type} [Field R] [CharZero R] : Submodule.span R (subIffIdeal R '' (U.map α.mulVecLin : CoeffConstantZeroCondition m)) =
    (Submodule.span R (subIffIdeal R '' U)).map (mvPolynomialInProof_5 R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, mvPolynomialIdentity_22]
theorem spanMembership_2 (P : IntermediateFieldMatrixSubmoduleData L J E A U) (h : SubalgebraMatrixCondition_2 L L' α) (hJImpl : matrixInProof_4 α * ad L ℝ J = ad L' ℝ J' * matrixInProof_4 α) (ne : ∀ i, mvPolynomialInProof_5 ℂ α *ᵥ P.e i ≠ 0)
    {U' : CoeffConstantZeroCondition m} (e : U.map α.mulVecLin = U') : ∃ P' : IntermediateFieldMatrixSubmoduleData L' J' E A U', P'.μ = P.μ ∧ (P.FullImpl → P'.FullImpl) := by
  subst e
  have b : ∀ x y, colIdentity L' ℂ (mvPolynomialInProof_5 ℂ α *ᵥ x) (mvPolynomialInProof_5 ℂ α *ᵥ y) = mvPolynomialInProof_5 ℂ α *ᵥ colIdentity L ℂ x y := fun x y => ((h.ofRealIdentity_3 ℂ).colIdentity x y).symm
  have j : ∀ y, colIdentity L' ℂ (comapIdentity J') (mvPolynomialInProof_5 ℂ α *ᵥ y) = mvPolynomialInProof_5 ℂ α *ᵥ colIdentity L ℂ (comapIdentity J) y := fun y => by
    have q : mvPolynomialInProof_5 ℂ α = (matrixInProof_4 α).map ofRealHom := Matrix.ext fun _ _ => by simp [mvPolynomialInProof_5, matrixInProof_4]
    have := congrArg (fun M => M.map ofRealHom) hJImpl
    simp only [Matrix.map_mul, ← q] at this
    rw [colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : MatrixMvPolynomialCondition n ℂ, (∀ k, v k ∈ E) → ∀ k, (mvPolynomialInProof_5 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (mvPolynomialInProof_5 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => mvPolynomialInProof_5 ℂ α *ᵥ P.e i, fun i => mvPolynomialInProof_5 ℂ α *ᵥ P.f i, P.c, P.μ, P.aevalIff_3, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [mulEqDiagonal, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [mvPolynomialPolynomial_3, j, P.torsionPoints, mulVec_smul]
  · rw [b, b, mvPolynomialPolynomial_3, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (submoduleIdentity_11 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (mvPolynomialPolynomial_3 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (mvPolynomialPolynomial_3 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [mvPolynomialPolynomial_3, b]
    exact P.colLeSpan _ (c W a) u σ k l
  · simp only [mvPolynomialPolynomial_3, b, a k l, mulVec_zero, and_self]

namespace PullBindCondition
variable (P : IntermediateFieldMatrixSubmoduleData L J E A U)
include P
theorem intermediateFieldGt : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (subIffIdeal ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (subIffIdeal ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [colIdentity, mvPolynomialIdentity_24, mvPolynomialIdentity_22] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (submoduleIff_3.1 this φ)
theorem aevalEqU {β : FlipCondition n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : mvPolynomialInProof_5 ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (mvPolynomialInProof_5 ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (mvPolynomialIdentity_22 β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem evalIffFilter (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : colIdentity L ℂ (comapIdentity J) (star (σ ∘ P.e i)) = star (colIdentity L ℂ (comapIdentity J) (σ ∘ P.e i)) := funext fun k => by
    simp [colIdentity, comapIdentityEqOfRealHom, mulVec, dotProduct]
  rw [P.torsionPoints, star_smul, ← e, P.torsionPoints] at s
  have := smul_left_injective ℂ (evalIffFilter P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end PullBindCondition
theorem valueNeZero_34 (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (a : J ∈ pts L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (comapIdentity J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [colIdentity, arithmeticEqMvPolynomial, u, v, valueEqZero, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.torsionPoints σ i).trans (by simp [h])⟩
  have z : comapIdentity J = 0 := xEqZero_2 a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (submoduleIff_3.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end PureShimura.Top.U
