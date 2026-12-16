import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsSaturated

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p N M : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : FlipCondition n A} {Z : MatrixMvPolynomialCondition n A} {φ : A →+* A}

theorem algebIdentityImp_2 {Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop}
    (h : ∀ p n l (H : SingleSubmoduleSpanCoprimeData n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A) → Q p H μ Λ c) : CharZeroLieRingCondition Q :=
  fun n l H s => (algebIdentity s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem arithmeticEqMvPolynomial (h : IsRegularIsAdicCompleteCondition p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem unfoldSystemEq (M : FlipCondition n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem mulEqPow_6 (h : CommuteIsHomogeneousCondition φ G G' c) (N : ℕ) : submonoidCharZero φ G' N * c = c.map (φ ^ N : A →+* A) * submonoidCharZero φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [submonoidCharZero, submonoidCharZero, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, unfoldSystemEq, mul_assoc]
theorem addEqPow_3 (N : ℕ) : submonoidCharZero φ G (N + 1) = G.map (φ ^ N : A →+* A) * submonoidCharZero φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← unfoldSystemEq]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem coeffMemW {G'' c' : FlipCondition n A} (a : CommuteIsHomogeneousCondition φ G G' c) (b : CommuteIsHomogeneousCondition φ G' G'' c') : CommuteIsHomogeneousCondition φ G G'' (c' * c) := by
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem continuousAtGtOfReal (a : CommuteIsHomogeneousCondition φ G G' c) (u : IsUnit c.det) : CommuteIsHomogeneousCondition φ G' G c⁻¹ := by
  rw [CommuteIsHomogeneousCondition, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem mvPolynomialInProof_41 {ψ : B →+* B} (a : CommuteIsHomogeneousCondition φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : CommuteIsHomogeneousCondition ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [CommuteIsHomogeneousCondition, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem comapIdentity_4 (a : submoduleInProof_38 p H μ Λ G) (τ : A →+* B) : submoduleInProof_38 p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, aevalIdentity_7 a τ, by rw [e, Matrix.map_mul, derivationSubmoduleIdentity]⟩
theorem valuationIdentity_14 (a : mvPolynomialInProof_6 p H Λ N Γ) (b : mvPolynomialInProof_6 p H Λ M Γ') : mvPolynomialInProof_6 p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨b1Impl, ⟨v, b2Impl⟩, b3Impl⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, submoduleAddSubmonoid.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 b3Impl fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, b1Impl, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', b2Impl, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem mvPolynomialInProof_73 (a : mvPolynomialInProof_6 p H Λ N Γ) (τ : A →+* B) : mvPolynomialInProof_6 p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using mulIdentity_161 τ a1 x, ⟨u.map τ, ?_⟩, submoduleAddSubmonoid.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem mvPolynomialInProof_100 (a : DerivationSubmoduleDiagonalCondition H Λ g) : mvPolynomialInProof_6 p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (analyticAtGtDet a), pow_zero, one_smul]⟩, a.2⟩
theorem mvPolynomialInProof_115 (a : DerivationSubmoduleDiagonalCondition H Λ g) (b : mvPolynomialInProof_6 p H Λ N Γ) (d : DerivationSubmoduleDiagonalCondition H Λ g') : mvPolynomialInProof_6 p H Λ N (g * Γ * g') := by
  simpa using valuationIdentity_14 (valuationIdentity_14 (mvPolynomialInProof_100 a) b) (mvPolynomialInProof_100 (p := p) d)
theorem isRegularDet (r : IsRegular (p : A)) (a : mvPolynomialInProof_6 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem polynomialIdentity (l : Lift p φ) (r : IsSaturatedSubalgebraCondition p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem mvPowerSeriesIdentity_2 (psImpl : PrimeLiftCondition) (hp : p.Prime) {m : ℕ} {ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A} (w : LiftDerivationConditionCondition p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((psImpl p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end PureShimura.PadicFrobenius.FrobeniusMatrices
