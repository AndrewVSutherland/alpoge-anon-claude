import P.SiegelModularVarieties.UniformizingMaps.ToFunCoeffMembership
import P.SiegelModularVarieties.UniformizingMaps.ToCImLm
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : matrixSymplecticGroup G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (nonUnitalSubalgebra G × nonUnitalSubalgebra G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : matrixSymplecticGroup G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem aGt_6 (a : ℂ) : Hom 0 fun _ : matrixSymplecticGroup G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem mvPolynomialIsHomogeneousXGt (i j : nonUnitalSubalgebra G) : Hom 1 fun c : matrixSymplecticGroup G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : matrixSymplecticGroup G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem gEqSubring [Fintype m] {e : ℕ} {F : m → matrixSymplecticGroup G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def MatrixAGtCondition (e : ℕ) (F : matrixSymplecticGroup G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem aGt_4 (a : Matrix m n ℂ) : MatrixAGtCondition 0 fun _ : matrixSymplecticGroup G ℂ => a := fun _ _ => aGt_6 _
theorem MatrixAGtCondition.mul [Fintype n] {e e' : ℕ} {F : matrixSymplecticGroup G ℂ → Matrix m n ℂ} {F' : matrixSymplecticGroup G ℂ → Matrix n k ℂ} (h : MatrixAGtCondition e F)
    (h' : MatrixAGtCondition e' F') : MatrixAGtCondition (e + e') fun c => F c * F' c := fun i j => gEqSubring fun l => (h i l).mul (h' l j)
theorem MatrixAGtCondition.natDegreeNeEval {e : ℕ} {F : matrixSymplecticGroup G ℂ → matrixSymplecticGroup g ℂ} (h : MatrixAGtCondition e F) (p : matrixSymplecticGroup g ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ) :
    MatrixAGtCondition e fun c => p (F c) := fun i j => by
  have h1 := gEqSubring fun a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => (h a.1 a.2).mul (aGt_6 (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [mvPolynomialEqSum_4 p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (submoduleAddSubmonoid G)} {𝒵 : Set (matrixSymplecticGroup G ℂ × ℂ)}
theorem evalMulAssocMem (C : FrameElimCondition Γ 𝒵) (e : ℕ) {F : matrixSymplecticGroup G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * castMatrix ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from mvPolynomialIdentity_2 a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem matrixEq_9 (C : FrameElimCondition Γ 𝒵) (e : ℕ) {F : matrixSymplecticGroup G ℂ → Matrix m n ℂ} (h : MatrixAGtCondition (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * castMatrix ℂ γ) = F z.1) {z : matrixSymplecticGroup G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (evalMulAssocMem C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem coeffMembershipEqInl_2 {R : Type} (A : matrixSymplecticGroup (g + r) R) (x y : idealMvPowerSeries_2 g) : coeffMembership A x y = A (e3Impl g r (.inl x)) (e3Impl g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem coeffMembershipIdentity_7 {c γ : matrixSymplecticGroup (g + r) ℂ} (h : ∀ x j, c (e3Impl g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (e3Impl g r (.inr (.inr j))) (e3Impl g r (.inl y)) = 0) : coeffMembership (c * γ) = coeffMembership c * coeffMembership γ := by
  ext x y
  have h1 : ∀ j, c (e3Impl g r (.inl x)) (e3Impl g r (.inr (.inl j))) = 0 := h x
  rw [coeffMembershipEqInl_2, Matrix.mul_apply, Matrix.mul_apply, ← (e3Impl g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, coeffMembershipEqInl_2]
def injectiveScalarColumnImage (x : matrixSymplecticGroup g ℂ) : matrixSymplecticGroup g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem mulIdentity_1000 (x y : matrixSymplecticGroup g ℂ) : injectiveScalarColumnImage (x * y) = injectiveScalarColumnImage y * injectiveScalarColumnImage x := by
  simp only [injectiveScalarColumnImage, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem oneIdentity_423 : injectiveScalarColumnImage (1 : matrixSymplecticGroup g ℂ) = 1 := by
  rw [injectiveScalarColumnImage, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem addBoundInl : LieSubmoduleCondition_5 := by
  intro _ addBound_3 prodEqMul g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := yEqIntegralBound addBound_3 hn
  have ne : ∀ (x : idealMvPowerSeries_2 g) (j : Fin r), e3Impl g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((e3Impl g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, castMatrix ℂ γ i (.inl (Fin.natAdd g j)) = (1 : matrixSymplecticGroup (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [castMatrix, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, castMatrix ℂ γ (e3Impl g r (.inr (.inr j))) (e3Impl g r (.inl y)) = 0) ∧
      injectiveScalarColumnImage (coeffMembership (castMatrix ℂ γ)) * coeffMembership (castMatrix ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, q1Impl, q2Impl⟩ := (prodEqMul g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← toCEqCastMatrix, q2Impl]
      simp [OptimalSubvarieties.toC, mulMembership, detEqFromCols]
    · rw [show coeffMembership (castMatrix ℂ γ) = castMatrix ℂ γ₀ by rw [castMatrix, castMatrix, q1Impl]; rfl, injectiveScalarColumnImage, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (castMatrix ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (castMatrixMemSymplecticGroup ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => evalMulAssocMem C 1 ((mvPolynomialIsHomogeneousXGt i (.inl (Fin.natAdd g j))).mul (mvPolynomialIsHomogeneousXGt i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * castMatrix ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, coeffMembership (z.1 * castMatrix ℂ γ) = coeffMembership z.1 * coeffMembership (castMatrix ℂ γ) := fun z hz γ hγ =>
    coeffMembershipIdentity_7 (fun x j => by
      have h1 := (sq j (e3Impl g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : MatrixAGtCondition 1 fun c : matrixSymplecticGroup (g + r) ℂ => coeffMembership c := fun i j => mvPolynomialIsHomogeneousXGt _ _
  have hd1Impl : MatrixAGtCondition 1 fun c : matrixSymplecticGroup (g + r) ℂ => injectiveScalarColumnImage (coeffMembership c) :=
    ((aGt_4 _).mul (e' := 1) fun i j => hp1 j i).mul (aGt_4 _)
  have k3 : ∀ y : matrixSymplecticGroup g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      coeffMembership (z.2⁻¹ • z.1) * OptimalSubvarieties.toC y * injectiveScalarColumnImage (coeffMembership (z.2⁻¹ • z.1)) = OptimalSubvarieties.toC y := fun y hy => by
    have h1 := matrixEq_9 C 1 ((hp1.mul (aGt_4 (OptimalSubvarieties.toC y))).mul hd1Impl) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, mulIdentity_1000, Matrix.mul_assoc (coeffMembership z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (coeffMembership (castMatrix ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [coeffMembershipEqOne, oneIdentity_423, Matrix.one_mul, Matrix.mul_one] at h1
  have k4 : ∀ y : matrixSymplecticGroup g ℂ, coeffMembership (z.2⁻¹ • z.1) * p (injectiveScalarColumnImage (coeffMembership (z.2⁻¹ • z.1)) * y * coeffMembership (z.2⁻¹ • z.1)) *
      injectiveScalarColumnImage (coeffMembership (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := matrixEq_9 C 2 ((hp1.mul (((hd1Impl.mul (aGt_4 y)).mul hp1).natDegreeNeEval p)).mul hd1Impl) (fun z hz γ hγ => by
      have i1Impl := (row γ hγ).2
      have i2Impl := mul_eq_one_comm.1 i1Impl
      have i3Impl : coeffMembership (castMatrix ℂ γ⁻¹) = injectiveScalarColumnImage (coeffMembership (castMatrix ℂ γ)) := (left_inv_eq_right_inv i1Impl (by
        rw [← coeffMembershipIdentity_7 (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← castMatrixIdentity,
          mul_inv_cancel, castMatrixEqOne, coeffMembershipEqOne])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [i3Impl, Matrix.inv_eq_right_inv i1Impl] at f2
      rw [Matrix.inv_eq_right_inv i2Impl] at f1
      rw [pm z hz γ hγ, mulIdentity_1000]
      generalize injectiveScalarColumnImage (coeffMembership (castMatrix ℂ γ)) = x' at *
      generalize coeffMembership (castMatrix ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z hZImpl => by
          have t1 := (hp (x' * Y * x)).2 Z hZImpl
          have t2 := (hp Y).2 _ (f1 Z hZImpl)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * injectiveScalarColumnImage (coeffMembership z.1) * y * (coeffMembership z.1 * x) = x' * (injectiveScalarColumnImage (coeffMembership z.1) * y * coeffMembership z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', i2Impl, Matrix.one_mul]) hz h0
    rwa [coeffMembershipEqOne, oneIdentity_423, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have k1Impl := k3 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [toCEqOne, Matrix.mul_one] at k1Impl
  have k2Impl := mul_eq_one_comm.1 k1Impl
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : MatrixAGtCondition 1 fun c : matrixSymplecticGroup (g + r) ℂ => c := mvPolynomialIsHomogeneousXGt
    have h2 := matrixEq_9 C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (aGt_4 _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (castMatrixMemSymplecticGroup ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← k3 y hy, Matrix.mul_assoc, k2Impl, Matrix.mul_one]
  · have h1 := k4 (coeffMembership (z.2⁻¹ • z.1) * a * injectiveScalarColumnImage (coeffMembership (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv k1Impl]
    generalize injectiveScalarColumnImage (coeffMembership (z.2⁻¹ • z.1)) = x' at *
    generalize coeffMembership (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, k2Impl, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
