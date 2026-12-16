import P.ShafarevichVarieties.ModuliHyperbolicity.KahlerInnerProductSpace

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge.B1Impl

theorem centerInvariant {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (hMulEqH : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (commuteInProof_12 : ⁅N, Λ⁆ = 0) (commuteInProof_61 : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (hEqInProof_56 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have hLeibnizLieIdentity : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, hMulEqH, commuteInProof_61, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have hNLeY : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, commuteInProof_12, hEqInProof_56, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, hMulEqH, hLeibnizLieIdentity, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, hEqInProof_56, commuteInProof_61, hLeibnizLieIdentity, hNLeY, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, hEqInProof_56, commuteInProof_61, hLeibnizLieIdentity, hNLeY, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem keyImpl {ε : ℂ} (hMulEqH : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (commuteInProof_12 : Commute N Λ) (commuteInProof_61 : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (hEqInProof_56 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact centerInvariant (𝔤 := A) hMulEqH hΛ (sub_eq_zero.2 commuteInProof_12.eq) (sub_eq_zero.2 commuteInProof_61.eq) hX hEqInProof_56 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem addEqCommute (hMulEqH : L * Λ - Λ * L = h) (commuteInProof_2 : Commute N L) (commuteInProof_12 : Commute N Λ) (sq : d * d = 0) (subInProof_13 : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (SubfieldExplicitInequalities : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := hMulEqH ▸ ((commuteInProof_2.mul_right commuteInProof_12).sub_right (commuteInProof_12.mul_right commuteInProof_2)).eq
  have IsOpenIsConnectedCondition : Commute L c := hc ▸ (commuteInProof_2.symm.mul_right subInProof_13).sub_right (subInProof_13.mul_right commuteInProof_2.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have supportEqUpdate : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * supportEqUpdate - supportEqUpdate * N - d * SubfieldExplicitInequalities - SubfieldExplicitInequalities * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (subInProof_13.add_right IsOpenIsConnectedCondition).smul_right _, (subInProof_13.sub_right IsOpenIsConnectedCondition).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • supportEqUpdate + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • supportEqUpdate + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • SubfieldExplicitInequalities - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • SubfieldExplicitInequalities) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem yEqMul_3 (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem yEqMul_4 (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem mulEqAdd_73 (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have cjImpl : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, cjImpl, pp, mul_zero, zero_mul], by rw [hp, cjImpl, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, cjImpl, cjImpl]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem endInProof_12 : InrInlCondition_2 (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem linearMapAddApply_2 (a : InrInlCondition_2 X X') (b : InrInlCondition_2 Y Y') : InrInlCondition_2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem linearMapSubApply (a : InrInlCondition_2 X X') (b : InrInlCondition_2 Y Y') : InrInlCondition_2 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem endMulApply (a : InrInlCondition_2 X X') (b : InrInlCondition_2 Y Y') : InrInlCondition_2 (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem starRingEndInProof_4 (c : ℂ) (a : InrInlCondition_2 X X') : InrInlCondition_2 (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem conjOfRealEnd (c : ℝ) (a : InrInlCondition_2 X X') : InrInlCondition_2 ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := starRingEndInProof_4 c a
  rwa [conj_ofReal] at b
theorem conjINegSmul {N L Λ : Module.End ℂ S} (a : InrInlCondition_2 N N) (b : InrInlCondition_2 L Λ) : InrInlCondition_2 (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := linearMapAddApply_2 a (starRingEndInProof_4 I (linearMapSubApply b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem distIdentity_47 (a : InrInlCondition_2 X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem detIdentity (a : InrInlCondition_2 X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := linearMapAddApply_2 a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem rangeEqIdeal {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (hMulEqH : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (commuteInProof_2 : Commute N L) (commuteInProof_12 : Commute N Λ) (sq : d * d = 0) (subInProof_13 : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (SubfieldExplicitInequalities : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (matrixInProof_63 : InrInlCondition_2 N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (EndAdjPsqKahlerData q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := addEqCommute hMulEqH commuteInProof_2 commuteInProof_12 sq subInProof_13 hd hc SubfieldExplicitInequalities hp hq
  obtain ⟨k1Impl, k2Impl⟩ := keyImpl hMulEqH hΛ commuteInProof_12 r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨k3, k4⟩ := keyImpl hMulEqH hΛ commuteInProof_12 r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at k1Impl
  rw [sub_self, zero_smul, sub_eq_zero] at k2Impl
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at k3
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at k4
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ yEqMul_4 s (s0 _ k3) (s2 _ k4)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ yEqMul_3 s (s1 _ k1Impl) (s0 _ k2Impl)
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := mulEqAdd_73 pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : InrInlCondition_2 d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have hMulEqCommute_3 : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((commuteInProof_2.sub_right commuteInProof_12).smul_right I)).symm.eq)
  have ac : InrInlCondition_2 c (σ * c * σ) := by
    have z := linearMapSubApply (endMulApply matrixInProof_63 ad) (endMulApply ad matrixInProof_63)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * hMulEqCommute_3) - hMulEqCommute_3 * d * σ
    rwa [← hc, y] at z
  have mulMemOfReal : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : InrInlCondition_2 p p' := by
    have z := conjOfRealEnd (1 / 2) (linearMapAddApply_2 ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [mulMemOfReal, ← hp, y] at z
  have aMembership : InrInlCondition_2 q q' := by
    have z := conjOfRealEnd (1 / 2) (linearMapSubApply ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [mulMemOfReal, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + q2Impl - qq - q1Impl + q6
  have l2Impl : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + q3Impl + q4Impl + q5
  refine ⟨⟨⟨aMembership, qq, ap, pp, q1Impl, q2Impl, qp, q3Impl, q4Impl, q5, q6⟩, e, e'⟩, r, a, b, fun u =>
    ⟨distIdentity_47 ad sq u, distIdentity_47 aMembership qq u, distIdentity_47 ap pp u, ?_, ?_⟩⟩
  · have z := detIdentity ad u
    rw [l2Impl, LinearMap.add_apply (_ * _), inner_add_right, ← detIdentity aMembership u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := detIdentity ap u
    rw [l1, ← detIdentity aMembership u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end ProjectiveVarieties.Hodge.B1Impl
