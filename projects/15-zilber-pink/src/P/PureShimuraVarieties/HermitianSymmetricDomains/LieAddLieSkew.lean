import P.PureShimuraVarieties.HermitianSymmetricDomains.SmulLieLieSkew

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.EvalSubmoduleCondition
open PureShimura.N.A Module

theorem maximalIdealIdentity_2 {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {E H F : A} (r1 : E * F = F * E + H)
    (r2 : H * E = E * H + 2 * E) (addBound : H * F = F * H - 2 * F) (c : E * E * E = 0) :
    E * E * H = -(2 * (E * E)) ∧ E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 ∧ H * H * H * H * H = 5 * (H * H * H) - 4 * H := by
  have d : ∀ (n : ℕ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := fun n x h e => by
    rw [← Nat.cast_smul_eq_nsmul K] at e
    exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h)
  have a : E * E * F = F * E * E + 2 * (E * H) + 2 * E := by
    linear_combination (norm := noncomm_ring) E * r1 + r1 * E + r2
  have a1 : E * E * H + 2 * (E * E) = 0 := d 3 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) c * F - F * c - E * a - r1 * E * E - r2 * E - E * r2)
  have a2 : E * H * H + E * H - F * E * E = 0 := d 2 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) a1 * F - E * E * addBound - a * H - F * a1)
  have a3 : H * H * H - 3 * (H * H) + 2 * H + F * E * H * H - 5 * (F * E * H) - F * F * E * E = 0 := by
    linear_combination (norm := noncomm_ring) a2 * F + F * a - E * H * addBound - E * addBound * H + E * addBound - r1 * (H * H - 3 * H + 2)
  have a4Impl : E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 := by
    linear_combination (norm := noncomm_ring) a2 * (H + 2) + F * a1
  exact ⟨eq_neg_of_add_eq_zero_left a1, a4Impl, by
    linear_combination (norm := noncomm_ring) a3 * (H * H + 3 * H + 2) - F * a4Impl * (H - 5) + F * F * a1 * (H + 1)⟩

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {e h f y u v w : G} {l : ℝ}
structure SpanBoundArithmeticActionCondition (e h f : G) : Prop where
  c : ∀ u : G, ⁅e, ⁅e, ⁅e, u⁆⁆⁆ = 0
  efImpl : ⁅e, f⁆ = h
  he : ⁅h, e⁆ = (2 : ℝ) • e
  hf : ⁅h, f⁆ = (-2 : ℝ) • f

namespace SpanBoundArithmeticActionCondition
variable (T : SpanBoundArithmeticActionCondition e h f)
include T
theorem iSqEval (u : G) : ⁅e, ⁅e, ⁅h, u⁆⁆⁆ = (-2 : ℝ) • ⁅e, ⁅e, u⁆⁆ ∧
    ⁅h, ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆⁆ = (5 : ℝ) • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ - (4 : ℝ) • ⁅h, u⁆ := by
  obtain ⟨a, -, b⟩ := maximalIdealIdentity_2 (K := ℝ) (E := ad e) (H := ad h) (F := ad f)
    (LinearMap.ext fun x => by simp [← T.efImpl]) (LinearMap.ext fun x => by
      have := leibniz_lie h e x
      simp [this, T.he, two_smul, two_mul, add_comm]) (LinearMap.ext fun x => by
      have := leibniz_lie h f x
      simp [this, T.hf, two_smul, two_mul, sub_eq_neg_add]) (LinearMap.ext T.c)
  have a := LinearMap.congr_fun a u
  have b := LinearMap.congr_fun b u
  simp only [End.mul_apply, LieAlgebra.ad_apply, LinearMap.neg_apply, LinearMap.sub_apply, End.ofNat_apply] at a b
  exact ⟨by rw [a]; module, by rw [b]; module⟩
theorem up (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅e, u⁆⁆ = (2 + l) • ⁅e, u⁆ := addIdentity_108 T.he a
theorem totalDegreeIffEval (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅f, u⁆⁆ = (-2 + l) • ⁅f, u⁆ := addIdentity_108 T.hf a
theorem finsuppStrictBound (a : ⁅h, u⁆ = l • u) (n : 2 < |l|) : u = 0 := by
  have b := (T.iSqEval u).2
  simp only [a, lie_smul, smul_smul, ← sub_smul] at b
  have k : 4 < l * l := by rw [← abs_mul_abs_self]; nlinarith
  refine (smul_eq_zero.1 (show (l * ((l * l - 1) * (l * l - 4))) • u = 0 by rw [← sub_eq_zero.2 b]; module)).resolve_left
    (mul_ne_zero (fun z => by rw [z] at k; linarith) (mul_pos (by linarith) (by linarith)).ne')
theorem factorialBound {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : 2 < l + k) : ⁅u, v⁆ = 0 :=
  T.finsuppStrictBound (addIdentity_108 a b) (n.trans_le (le_abs_self _))
theorem leibnizLieFactorialBoundEq (a : ⁅h, u⁆ = l • u) (n : 0 < l) : ⁅e, ⁅f, u⁆⁆ = l • u := by
  rw [leibniz_lie, T.efImpl, a, T.factorialBound T.he a (by linarith), lie_zero, add_zero]
theorem mulEqSubring (u : G) : ∃ a b c d g : G, u = a + b + c + d + g ∧ ⁅h, a⁆ = (-2 : ℝ) • a ∧ ⁅h, b⁆ = (-1 : ℝ) • b ∧
    ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g := by
  let s := fun a b c d g : ℝ => a • u + b • ⁅h, u⁆ + c • ⁅h, ⁅h, u⁆⁆ + d • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ + g • ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆
  refine ⟨s 0 (1 / 12) (-1 / 24) (-1 / 12) (1 / 24), s 0 (-2 / 3) (2 / 3) (1 / 6) (-1 / 6), s 1 0 (-5 / 4) 0 (1 / 4),
    s 0 (2 / 3) (2 / 3) (-1 / 6) (-1 / 6), s 0 (-1 / 12) (-1 / 24) (1 / 12) (1 / 24), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [s, lie_add, lie_smul, (T.iSqEval u).2] <;> module
end SpanBoundArithmeticActionCondition

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem valueEqZero_1446 (C : AddSubgroupIsOpenDifferentiableOn κ θ) {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : l + k ≠ 0) : κ u v = 0 := by
  have := C.fderivIdentity h u v
  simp only [a, b, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith)).resolve_left n
theorem SpanBoundArithmeticActionCondition.aevalIff (T : SpanBoundArithmeticActionCondition e h f) (C : AddSubgroupIsOpenDifferentiableOn κ θ) (a : ⁅h, u⁆ = l • u) (n : ∀ w, ⁅h, w⁆ = -l • w → κ w u = 0) : u = 0 := by
  have z : ∀ (k : ℝ) w, ⁅h, w⁆ = k • w → κ u w = 0 := fun k w b =>
    (eq_or_ne (l + k) 0).elim (fun c => (C.symm _ _).trans (n w (by rwa [neg_eq_of_add_eq_zero_right c]))) (valueEqZero_1446 C a b)
  obtain ⟨a, b, c, d, g, s, a1, b1Impl, c1, d1, g1⟩ := T.mulEqSubring (θ u)
  exact C.valueEqZero_59 (by simp only [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, s, map_add, z _ _ a1, z _ _ b1Impl, z _ _ c1, z _ _ d1, z _ _ g1, add_zero, neg_zero])
theorem SpanBoundArithmeticActionCondition.bIdentity (T : SpanBoundArithmeticActionCondition e h f) (C : AddSubgroupIsOpenDifferentiableOn κ θ) (n : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w u = 0) : ∃ b c d g : G, u = b + c + d + g ∧
    ⁅h, b⁆ = (-1 : ℝ) • b ∧ ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g ∧
      ((∀ w, ⁅h, w⁆ = (1 : ℝ) • w → κ w u = 0) → b = 0) := by
  obtain ⟨a, b, c, d, g, rfl, a1, b1Impl, c1, d1, g1⟩ := T.mulEqSubring u
  obtain rfl : a = 0 := T.aevalIff C a1 fun w m => by
    rw [neg_neg] at m
    simpa [valueEqZero_1446 C m b1Impl (by norm_num), valueEqZero_1446 C m c1 (by norm_num), valueEqZero_1446 C m d1 (by norm_num), valueEqZero_1446 C m g1 (by norm_num)] using n w m
  exact ⟨b, c, d, g, by rw [zero_add], b1Impl, c1, d1, g1, fun n => T.aevalIff C b1Impl fun w m => by
    rw [neg_neg] at m
    simpa [valueEqZero_1446 C m c1 (by norm_num), valueEqZero_1446 C m d1 (by norm_num), valueEqZero_1446 C m g1 (by norm_num)] using n w m⟩
theorem SpanBoundArithmeticActionCondition.lift (T : SpanBoundArithmeticActionCondition e h f) (C : AddSubgroupIsOpenDifferentiableOn κ θ) (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v)
    (n : ∀ w, ⁅h, w⁆ = (1 : ℝ) • w ∨ ⁅h, w⁆ = (2 : ℝ) • w → κ w (θ (h + u + v)) = 0) : θ (h + u + v) = -(h + u + v) := by
  obtain ⟨b', c, d, g, s, -, c1, d1, g1, z⟩ := T.bIdentity C fun w m => n w (.inr m)
  obtain rfl := z fun w m => n w (.inl m)
  have h0 : ⁅h, h⁆ = (0 : ℝ) • h := by simp
  have t : ∀ w : G, ⁅h, w⁆ = (2 : ℝ) • w → ⁅h + u + v, w⁆ = (2 : ℝ) • w ∧ ⁅θ (h + u + v), w⁆ = ⁅c, w⁆ := fun w m => by
    simp [s, m, T.factorialBound a m (by norm_num), T.factorialBound b m (by norm_num), T.factorialBound d1 m (by norm_num), T.factorialBound g1 m (by norm_num), -map_add]
  have k : ⁅c, e⁆ + (2 : ℝ) • e = 0 := C.valueEqZero_59 (by
    have m : ⁅h, ⁅c, e⁆ + (2 : ℝ) • e⁆ = (2 : ℝ) • (⁅c, e⁆ + (2 : ℝ) • e) := by rw [lie_add, addIdentity_108 c1 T.he, lie_smul, T.he]; module
    have := C.valueEqZero_159 (θ (h + u + v)) e (⁅c, e⁆ + (2 : ℝ) • e)
    rw [C.sq, (t _ m).1, (t _ T.he).2, map_smul] at this
    rw [map_add (matrixInProof_56 κ θ), LinearMap.add_apply, this, map_smul (matrixInProof_56 κ θ), LinearMap.smul_apply, neg_add_cancel])
  have k2Impl : κ h (h + c) = 0 := by
    have := C.fderivIdentity e f (h + c)
    rw [T.efImpl, ← lie_skew, add_lie, T.he, add_comm _ ⁅c, e⁆, k] at this
    simpa using this
  have k3 : κ (h + u + v) (h + u + v + θ (h + u + v)) = 0 := by
    rw [s]
    rw [map_add] at k2Impl
    simp [valueEqZero_1446 C h0 a, valueEqZero_1446 C h0 b, valueEqZero_1446 C h0 d1, valueEqZero_1446 C h0 g1, valueEqZero_1446 C a h0, valueEqZero_1446 C b h0, valueEqZero_1446 C a c1, valueEqZero_1446 C b c1, k2Impl,
      valueEqZero_1446 C a a, valueEqZero_1446 C b b, valueEqZero_1446 C a d1, valueEqZero_1446 C b g1, valueEqZero_1446 C a b (by norm_num), valueEqZero_1446 C b a (by norm_num),
      valueEqZero_1446 C a g1 (by norm_num), valueEqZero_1446 C b d1 (by norm_num)]
  generalize h + u + v = H at *
  refine eq_neg_of_add_eq_zero_right (C.valueEqZero_59 ?_)
  have : θ (H + θ H) = H + θ H := by rw [map_add, C.sq, add_comm]
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, this, map_add κ, LinearMap.add_apply, C.iso, this, k3, add_zero, neg_zero]

structure Pt (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) : Prop extends AddSubgroupIsOpenDifferentiableOn κ θ where
  polynomialMvPolynomial : ∀ u, θ u = u + (2 : ℝ) • ⁅y, ⁅y, u⁆⁆
  cbImpl : ∀ u : G, ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = -⁅y, u⁆
namespace Pt
variable (P : Pt κ θ y)
include P
theorem evalEqSuccAbove (u : G) : θ ⁅y, u⁆ = -⁅y, u⁆ := by rw [P.polynomialMvPolynomial, P.cbImpl]; module
theorem evalEqFderivGt (u v : G) : matrixInProof_56 κ θ u ⁅y, v⁆ = κ u ⁅y, v⁆ := by rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, P.evalEqSuccAbove, map_neg, neg_neg]
theorem atTopElim (u : G) : matrixInProof_56 κ θ u u = 2 * matrixInProof_56 κ θ ⁅y, u⁆ ⁅y, u⁆ - κ u u := by
  rw [P.evalEqFderivGt, P.fderivIdentity, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, P.polynomialMvPolynomial, map_add, map_smul, smul_eq_mul]; ring
theorem q2Impl (u : G) : matrixInProof_56 κ θ ⁅y, ⁅y, u⁆⁆ ⁅y, ⁅y, u⁆⁆ = matrixInProof_56 κ θ ⁅y, u⁆ ⁅y, u⁆ := by rw [P.evalEqFderivGt, P.evalEqFderivGt, P.fderivIdentity, P.cbImpl, map_neg, neg_neg]
theorem existsCharZeroIsAlgClosed (T : SpanBoundArithmeticActionCondition e h f) {c : G} (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v) (d : ⁅h, c⁆ = (2 : ℝ) • c)
    (m : ⁅y, h + u + v - ⁅y, c⁆⁆ = 0) : θ (h + u + v) = -(h + u + v) := T.lift P.toAddSubgroupIsOpenDifferentiableOn a b fun w n => by
  obtain ⟨l, analyticAtInProof, n⟩ : ∃ l : ℝ, 0 < l ∧ ⁅h, w⁆ = l • w := n.elim (⟨1, one_pos, ·⟩) (⟨2, two_pos, ·⟩)
  have := P.fderivIdentity c w y
  rw [T.factorialBound d n (by linarith), ← lie_skew c] at this
  rw [lie_sub, sub_eq_zero] at m
  rw [P.polynomialMvPolynomial, m, P.cbImpl]
  simpa [valueEqZero_1446 P.toAddSubgroupIsOpenDifferentiableOn n (k := 0) (v := h) (by simp) (by linarith), valueEqZero_1446 P.toAddSubgroupIsOpenDifferentiableOn n a (by linarith),
    valueEqZero_1446 P.toAddSubgroupIsOpenDifferentiableOn n b (by linarith)] using this.symm
variable [FiniteDimensional ℝ G]
theorem star (T : SpanBoundArithmeticActionCondition e h f) (hy : ∀ a m w : G, ⁅y, m⁆ = a → ⁅y, a⁆ = -m → ⁅h, w⁆ = (1 : ℝ) • w → ∀ ε > 0, ∃ (t : ℝ) (θ' : G →ₗ[ℝ] G),
    AddSubgroupIsOpenDifferentiableOn κ θ' ∧ matrixInProof_56 κ θ' w w ≤ ε ∧ θ' (m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆) = -(m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆)) :
    ∃ u v c : G, ⁅h, u⁆ = (1 : ℝ) • u ∧ ⁅h, v⁆ = (2 : ℝ) • v ∧ ⁅h, c⁆ = (2 : ℝ) • c ∧ ⁅y, h + u + v - ⁅y, c⁆⁆ = 0 := by
  have C := P.toAddSubgroupIsOpenDifferentiableOn
  obtain ⟨_, ⟨_, r1, rfl⟩, o⟩ := P.proj ((ev h 1 ⊔ ev h 2 ⊔ (ev h 2).map (ad y)).map (ad y)) ⁅y, h⁆
  obtain ⟨_, r2, _, ⟨c, c1, rfl⟩, rfl⟩ := Submodule.mem_sup.1 r1
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r2
  refine ⟨-u, -v, c, jMemSubmoduleMatrix.1 (neg_mem u1), jMemSubmoduleMatrix.1 (neg_mem v1), jMemSubmoduleMatrix.1 c1, ?_⟩
  have e1 : ⁅y, h⁆ - ad y (u + v + ad y c) = ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    simp only [LieAlgebra.ad_apply, ← lie_sub]; congr 1; abel
  have powBoundInProof : matrixInProof_56 κ θ ⁅y, h⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ = matrixInProof_56 κ θ ⁅y, h + -u + -v - ⁅y, c⁆⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    rw [← e1, map_sub (matrixInProof_56 κ θ), LinearMap.sub_apply, o _ ⟨_, r1, rfl⟩, sub_zero]
  rw [e1] at o
  generalize h + -u + -v - ⁅y, c⁆ = z at *
  have elimSubmodule : ∀ w ∈ ev h 1 ⊔ ev h 2, κ w ⁅y, ⁅y, z⁆⁆ = 0 := fun w n => by
    simpa [P.evalEqFderivGt, P.fderivIdentity] using o _ ⟨w, Submodule.mem_sup_left n, rfl⟩
  have om : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w ⁅y, z⁆ = 0 := fun w n => by
    simpa [P.evalEqFderivGt, P.fderivIdentity, P.cbImpl, -lie_skew] using o _ ⟨_, Submodule.mem_sup_right ⟨w, jMemSubmoduleMatrix.2 n, rfl⟩, rfl⟩
  obtain ⟨b, a0, a1, a2, mulBoundInProof, -, hGcdDvdRightIdentity_2, hGcdDvdRightIdentity, hPowEqRpowNonneg_5, k⟩ := T.bIdentity C fun w n => elimSubmodule w (Submodule.mem_sup_right (jMemSubmoduleMatrix.2 n))
  obtain rfl := k fun w n => elimSubmodule w (Submodule.mem_sup_left (jMemSubmoduleMatrix.2 n))
  obtain ⟨b, m0, m1, prodEqMul, smImpl, b1Impl, hMaxEqLeAntisymm, hCardBound_3, hBIdentity_6, k⟩ := T.bIdentity C om
  have singleIdentity : ⁅h, ⁅e, ⁅y, ⁅y, z⁆⁆⁆⁆ = (2 : ℝ) • ⁅e, ⁅y, ⁅y, z⁆⁆⁆ := by
    simpa [mulBoundInProof, T.factorialBound T.he hGcdDvdRightIdentity (by norm_num), T.factorialBound T.he hPowEqRpowNonneg_5 (by norm_num)] using T.up hGcdDvdRightIdentity_2
  have em : ⁅e, ⁅e, ⁅y, z⁆⁆⁆ = 0 := by
    simp [smImpl, T.factorialBound T.he (T.up b1Impl) (by norm_num), T.factorialBound T.he (T.up hMaxEqLeAntisymm) (by norm_num), T.factorialBound T.he hCardBound_3 (by norm_num),
      T.factorialBound T.he hBIdentity_6 (by norm_num)]
  obtain rfl := k fun w n => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => by
    have nn := (C.valueNonneg_12 ⁅y, z⁆).trans_eq (P.evalEqFderivGt _ _)
    obtain ⟨t, θ', C', q, p⟩ := hy _ _ w rfl (P.cbImpl z) n (ε / (κ ⁅y, z⁆ ⁅y, z⁆ + 1)) (by positivity)
    rw [em, smul_zero, sub_zero] at p
    have := C'.integralBound w (⁅y, z⁆ + t • ⁅e, ⁅y, ⁅y, z⁆⁆⁆)
    rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4 _ (_ + _), AddSubgroupIsOpenDifferentiableOn.idealIdentity_4 _ (_ + _), p] at this
    simp only [map_neg, neg_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, valueEqZero_1446 C n singleIdentity (by norm_num),
      valueEqZero_1446 C singleIdentity singleIdentity (by norm_num), om _ singleIdentity, C.symm ⁅y, z⁆ ⁅e, _⁆, smul_zero, add_zero] at this
    rw [le_div_iff₀ (by positivity)] at q
    nlinarith [C'.valueNonneg_12 w]) (sq_nonneg _))
  obtain ⟨_, r, o⟩ := P.proj (ev h 1 ⊔ ev h 2) h
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r
  have primrecGtUnpair := jMemSubmoduleMatrix.1 (neg_mem u1)
  have v2 := jMemSubmoduleMatrix.1 (neg_mem v1)
  have H := T.lift C primrecGtUnpair v2 fun w n => by
    have := o w (n.elim (fun n => Submodule.mem_sup_left (jMemSubmoduleMatrix.2 n)) fun n => Submodule.mem_sup_right (jMemSubmoduleMatrix.2 n))
    rwa [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, neg_eq_zero, show h - (u + v) = h + -u + -v by abel] at this
  have z1Impl : ⁅h + -u + -v, ⁅y, z⁆⁆ = 0 := C.valueEqZero_59 (by
    have s : ⁅h + -u + -v, ⁅y, z⁆⁆ = (m1 + ⁅-u, m0⁆) + ((2 : ℝ) • prodEqMul + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      simp only [smImpl, add_lie, lie_add, zero_add, hMaxEqLeAntisymm, hCardBound_3, hBIdentity_6, T.factorialBound primrecGtUnpair hBIdentity_6 (by norm_num), T.factorialBound v2 hCardBound_3 (by norm_num),
        T.factorialBound v2 hBIdentity_6 (by norm_num)]
      module
    have s1 : ⁅h, m1 + ⁅-u, m0⁆⁆ = (1 : ℝ) • (m1 + ⁅-u, m0⁆) := by rw [lie_add, hCardBound_3, addIdentity_108 primrecGtUnpair hMaxEqLeAntisymm]; module
    have s2 : ⁅h, (2 : ℝ) • prodEqMul + ⁅-u, m1⁆ + ⁅-v, m0⁆⁆ = (2 : ℝ) • ((2 : ℝ) • prodEqMul + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      rw [lie_add, lie_add, lie_smul, hBIdentity_6, addIdentity_108 primrecGtUnpair hCardBound_3, addIdentity_108 v2 hMaxEqLeAntisymm]; module
    rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.lie, H, P.evalEqSuccAbove, neg_lie, lie_neg, neg_neg, s, map_add, map_add κ, LinearMap.add_apply, LinearMap.add_apply,
      valueEqZero_1446 C s1 s1 (by norm_num), valueEqZero_1446 C s1 s2 (by norm_num), valueEqZero_1446 C s2 s1 (by norm_num), valueEqZero_1446 C s2 s2 (by norm_num)]
    simp)
  have z2Impl := C.fderivIdentity ⁅y, z⁆ (h + -u + -v) y
  rw [← lie_skew ⁅y, z⁆ (_ + _), z1Impl, ← lie_skew ⁅y, z⁆ y] at z2Impl
  refine C.valueEqZero_59 ?_
  rw [← powBoundInProof, P.evalEqFderivGt, P.fderivIdentity]
  simpa [elimSubmodule u (Submodule.mem_sup_left u1), elimSubmodule v (Submodule.mem_sup_right v1), -lie_skew] using z2Impl.symm
end Pt

theorem hsbImpl [FiniteDimensional ℝ G] (C : AddSubgroupIsOpenDifferentiableOn κ θ) {B : ℝ} (b : ∀ v, matrixInProof_56 κ θ ⁅u, v⁆ ⁅u, v⁆ ≤ B * matrixInProof_56 κ θ v v) :
    matrixInProof_56 κ θ u u ≤ finrank ℝ G * B := by
  let _ := C.sMemEval.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.sMemEval.toCore
  let o := stdOrthonormalBasis ℝ G
  have e : matrixInProof_56 κ θ (θ u) (θ u) = ∑ i, matrixInProof_56 κ θ ⁅θ (θ u), o i⁆ ⁅θ (θ u), o i⁆ := by
    rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.tr, LinearMap.trace_eq_sum_inner _ o, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.matrixIdentity_134 _ _).trans (C.valueEqZero_159 _ _ _))
  rw [← C.matrixIdentity_166, e, C.sq]
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => (b _).trans_eq ?_).trans_eq (by simp)
  rw [show matrixInProof_56 κ θ (o i) (o i) = 1 from (real_inner_self_eq_norm_sq (o i)).trans (by rw [o.norm_eq_one, one_pow]), mul_one]
theorem heightConjectureIffRoot (C : AddSubgroupIsOpenDifferentiableOn κ θ) : ∃ q : Seminorm ℝ G, ∀ u, q u ^ 2 = matrixInProof_56 κ θ u u := by
  let _ := C.sMemEval.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.sMemEval.toCore
  exact ⟨normSeminorm ℝ G, fun u => (real_inner_self_eq_norm_sq u).symm⟩

omit [LieRing G] [LieAlgebra ℝ G] in
theorem addBound_473 {S : G → Prop} {φ ν : G → ℝ} {B c : ℝ} (n : ∀ u, 0 ≤ ν u) (constantZeroImpl : 0 ≤ B) (c0 : 0 ≤ c) (a : ∀ u, S u → φ u ≤ B * ν u)
    (s : ∀ b, 0 ≤ b → (∀ u, S u → φ u ≤ b * ν u) → ∀ u, S u → φ u ≤ (b / 2 + c) * ν u) (m : S u) : φ u ≤ (1 + 2 * c) * ν u := by
  have k : ∀ j : ℕ, ∀ u, S u → φ u ≤ (B / 2 ^ j + 2 * c) * ν u := fun j => by
    induction j with
    | zero => exact fun u m => (a u m).trans (mul_le_mul_of_nonneg_right (by simpa) (n u))
    | succ j i => exact fun u m => (s _ (by positivity) i u m).trans_eq (by ring)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B one_lt_two
  exact (k j u m).trans (mul_le_mul_of_nonneg_right (add_le_add_left ((div_le_one (by positivity)).2 hj.le) _) (n u))

theorem powBoundInProof_510 (P : Pt κ θ y) (T : SpanBoundArithmeticActionCondition e h f) (ν : Seminorm ℝ G) {c t : ℝ} (c1 : 1 ≤ c) (t0 : 0 ≤ t)
    (colIdentity : ∀ a b, ν ⁅a, b⁆ ≤ c * (ν a * ν b)) (mvPolynomialIff : ∀ a, -κ a a ≤ (c * ν a) ^ 2) (qy : matrixInProof_56 κ θ y y ≤ c ^ 2)
    (ne : ∀ u, ν ⁅e, u⁆ ≤ c * ν u) (existsNumberFieldFinrank : ∀ u, ν ⁅f, u⁆ ≤ c * ν u)
    (hy : ∀ u m, m = ⁅y, u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆⁆ → matrixInProof_56 κ θ m m ≤ (c * ν u) ^ 2) (l : ℤ)
    (a : ⁅h, w⁆ = (l : ℝ) • w) : matrixInProof_56 κ θ w w * (1 + t) ^ l ≤ 200 * c ^ 10 * ν w ^ 2 := by
  have C := P.toAddSubgroupIsOpenDifferentiableOn
  obtain ⟨q, hq⟩ := heightConjectureIffRoot C
  obtain ⟨p, hp⟩ : ∃ p : Seminorm ℝ G, ∀ u, p u = q ⁅y, u⁆ := ⟨q.comp (ad y), fun _ => rfl⟩
  have c0 : 0 ≤ c := by linarith
  have n0 := apply_nonneg ν
  have p0 := apply_nonneg p
  have q0 := apply_nonneg q
  have finsuppAntidiagIffDegree : ∀ {i j : ℕ} {z : ℝ}, i ≤ j → 0 ≤ z → c ^ i * z ≤ c ^ j * z := fun l z => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 l) z
  have cs : ∀ u v, |matrixInProof_56 κ θ u v| ≤ q u * q v := fun u v => abs_le_of_sq_le_sq' (by rw [mul_pow, hq, hq]; exact C.integralBound u v) (by positivity) |> abs_le.2
  have qq : ∀ u, q u ^ 2 = 2 * p u ^ 2 - κ u u := fun u => by rw [hp, hq, hq, P.atTopElim]
  have castIdentity : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → k ≠ 0 → matrixInProof_56 κ θ u u = 2 * p u ^ 2 := fun a k => by
    rw [← hq, qq, valueEqZero_1446 C a a (add_self_eq_zero.not.2 k), sub_zero]
  have pj : ∀ u, p ⁅y, u⁆ = p u := fun u => (sq_eq_sq₀ (p0 _) (p0 _)).1 (by rw [hp, hp, hq, hq, P.q2Impl])
  have st : ∀ (r : Seminorm ℝ G) u, r (t • u) = t * r u := fun r u => by rw [map_smul_eq_mul, Real.norm_of_nonneg t0]
  have hy : ∀ u, p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆) ≤ c * ν u := fun u =>
    (sq_le_sq₀ (p0 _) (by positivity)).1 (by rw [hp, hq]; exact hy u _ rfl)
  have triImpl : ∀ u, p u ≤ t ^ 2 / 2 * p ⁅e, ⁅e, u⁆⁆ + t * p ⁅e, u⁆ + c * ν u := fun u => by
    have a := le_map_add_map_sub p u ((t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆)
    have b := le_map_add_map_sub p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆) ⁅y, t • ⁅e, u⁆⁆
    rw [pj, st] at b
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at a
    linarith [hy u]
  have hJumpBound : ∀ v, ⁅e, ⁅e, v⁆⁆ = 0 → (t * p ⁅e, v⁆) ^ 2 ≤ c * (t * q ⁅v, ⁅e, v⁆⁆) + c * ν v * (t * p ⁅e, v⁆) := fun v z => by
    have k := hy v
    rw [z, smul_zero, sub_zero] at k
    rw [← st p, ← st q, ← lie_smul t v]
    generalize t • ⁅e, v⁆ = w at *
    obtain ⟨d, rfl⟩ : ∃ d, v = d + ⁅y, w⁆ := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at k
    have a := (abs_le.1 (cs ⁅d + ⁅y, w⁆, w⁆ y)).2
    have b := (abs_le.1 (cs ⁅y, ⁅y, d⁆⁆ ⁅y, w⁆)).2
    have y1Impl : q y ≤ c := (sq_le_sq₀ (q0 _) c0).1 ((hq y).trans_le qy)
    rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, P.polynomialMvPolynomial, lie_self, lie_zero, smul_zero, add_zero, C.fderivIdentity, neg_neg, ← lie_skew, lie_add, map_neg, map_add] at a
    rw [← hp, ← hp, pj, P.evalEqFderivGt, C.symm, C.fderivIdentity, P.cbImpl, map_neg, neg_neg] at b
    have g : p w ^ 2 = -κ w ⁅y, ⁅y, w⁆⁆ := by rw [hp, hq, P.evalEqFderivGt, C.fderivIdentity]
    nlinarith [mul_le_mul_of_nonneg_left y1Impl (q0 ⁅d + ⁅y, w⁆, w⁆), mul_le_mul_of_nonneg_right k (p0 w)]
  have hi : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → 0 < k → p u ≤ c * ν u := fun {_ u} a k => by
    simpa [T.factorialBound T.he a (by linarith)] using triImpl u
  have w2Impl : ∀ {u}, ⁅h, u⁆ = (2 : ℝ) • u → t * p u ≤ 5 * c ^ 3 * ν u := fun {u} m =>
    (addBound_473 (S := fun u => ⁅h, u⁆ = (2 : ℝ) • u) (φ := fun u => t * p u) (B := t * c) (c := 2 * c ^ 3) n0 (by positivity) (by positivity)
      (fun u m => (mul_le_mul_of_nonneg_left (hi m two_pos) t0).trans_eq (by ring)) (fun b b0Impl i u m => by
        obtain ⟨v, v0, ev, normedFieldEqNorm⟩ : ∃ v : G, ⁅h, v⁆ = (0 : ℝ) • v ∧ ⁅e, v⁆ = u ∧ ν v ≤ c * ν u := ⟨(2⁻¹ : ℝ) • ⁅f, u⁆, by simp [T.totalDegreeIffEval m],
          by simp [T.leibnizLieFactorialBoundEq m two_pos], by rw [map_smul_eq_mul]; norm_num; linarith [existsNumberFieldFinrank u, n0 ⁅f, u⁆]⟩
        have k := hJumpBound v (by rw [ev, T.factorialBound T.he m (by norm_num)])
        have m' := addIdentity_108 v0 m
        rw [ev] at k
        rw [zero_add] at m'
        have a1 : q ⁅v, u⁆ ≤ 2 * p ⁅v, u⁆ := (sq_le_sq₀ (q0 _) (by positivity)).1 (by rw [hq, castIdentity m' two_ne_zero]; nlinarith)
        have a2 : t * q ⁅v, u⁆ ≤ 2 * (b * (c * (c * ν u * ν u))) := (mul_le_mul_of_nonneg_left a1 t0).trans (by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((i _ m').trans (by gcongr; exact (colIdentity _ _).trans (by gcongr))) two_pos.le)
        have a3 : c * ν v ≤ c ^ 3 * ν u := (mul_le_mul_of_nonneg_left normedFieldEqNorm c0).trans (by linarith [finsuppAntidiagIffDegree (i := 2) (j := 3) (by norm_num) (n0 u)])
        have toOverBaseChange : 0 ≤ t * p u := by positivity
        have z0 : 0 ≤ c ^ 3 * ν u := by positivity
        have b1Impl : 0 ≤ b * ν u := by positivity
        have k2Impl : (t * p u) ^ 2 ≤ 2 * (b * ν u) * (c ^ 3 * ν u) + c ^ 3 * ν u * (t * p u) := by
          linarith [mul_le_mul_of_nonneg_left a2 c0, mul_le_mul_of_nonneg_right a3 toOverBaseChange]
        rw [show (b / 2 + 2 * c ^ 3) * ν u = b * ν u / 2 + 2 * (c ^ 3 * ν u) by ring]
        generalize t * p u = φ at *
        generalize c ^ 3 * ν u = z at *
        generalize b * ν u = b at *
        by_contra! g
        nlinarith [sq_nonneg (b / 2 - z), mul_self_lt_mul_self (by positivity : 0 ≤ b / 2 + z) (by linarith : b / 2 + z < φ - z)]) m).trans
      (by linarith [finsuppAntidiagIffDegree (i := 0) (j := 3) (by norm_num) (n0 u)])
  have finsuppStrictBound : ∀ {u}, ⁅h, u⁆ = (0 : ℝ) • u → p u ≤ 6 * c ^ 4 * ν u ∧ q u ≤ 13 * c ^ 4 * ν u := fun {u} m => by
    have m' := T.up m
    rw [add_zero] at m'
    have a := triImpl u
    rw [T.factorialBound T.he m' (by norm_num), map_zero] at a
    have b := finsuppAntidiagIffDegree (i := 1) (j := 4) (by norm_num) (n0 u)
    have d : q u ≤ 2 * p u + c * ν u := (sq_le_sq₀ (q0 _) (by positivity)).1 (by
      nlinarith [qq u, mvPolynomialIff u, mul_nonneg (p0 u) (mul_nonneg c0 (n0 u))])
    constructor <;> linarith [w2Impl m', mul_le_mul_of_nonneg_left (ne u) (pow_nonneg c0 3)]
  have w1Impl : ∀ {v}, ⁅h, v⁆ = (-1 : ℝ) • v → t * p ⁅e, v⁆ ^ 2 ≤ 14 * c ^ 7 * ν v ^ 2 := fun {v} m => by
    have m' := T.up m
    have k := hJumpBound v (T.factorialBound T.he m' (by norm_num))
    have a : q ⁅v, ⁅e, v⁆⁆ ≤ 13 * c ^ 4 * (c * (ν v * (c * ν v))) :=
      (finsuppStrictBound (by simpa [show (-1 : ℝ) + (2 + -1) = 0 by norm_num] using addIdentity_108 m m')).2.trans (by gcongr; exact (colIdentity _ _).trans (by gcongr; exact ne v))
    have b : p ⁅e, v⁆ ≤ c * (c * ν v) := (hi m' (by norm_num)).trans (by gcongr; exact ne v)
    rcases t0.eq_or_lt with rfl | t1
    · rw [zero_mul]; positivity
    refine le_of_mul_le_mul_left ?_ t1
    linarith [mul_le_mul_of_nonneg_left a (mul_nonneg c0 t0), mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg c0 (n0 v)) t0),
      finsuppAntidiagIffDegree (i := 3) (j := 7) (by norm_num) (mul_nonneg t0 (sq_nonneg (ν v)))]
  have s0 := sq_nonneg (ν w)
  have t1 : 0 < 1 + t := by linarith
  by_cases g : 2 < |l|
  · rw [T.finsuppStrictBound a (by exact_mod_cast g)]; simp
  obtain ⟨g1, g2⟩ := abs_le.1 (not_lt.1 g)
  interval_cases l <;> push_cast at a
  · have m := T.up a
    rw [add_neg_cancel] at m
    have m' := T.up m
    rw [add_zero] at m'
    have b : p w ≤ 9 * (c ^ 5 * ν w) * (1 + t) := by
      have x := (w2Impl m').trans (show _ ≤ 5 * c ^ 3 * (c * (c * ν w)) by gcongr; exact (ne _).trans (by gcongr; exact ne w))
      have x' := (finsuppStrictBound m).1.trans (show _ ≤ 6 * c ^ 4 * (c * ν w) by gcongr; exact ne w)
      linarith [triImpl w, mul_le_mul_of_nonneg_left x t0, mul_le_mul_of_nonneg_left x' t0, finsuppAntidiagIffDegree (i := 1) (j := 5) (by norm_num) (n0 w),
        mul_nonneg (pow_nonneg c0 5) (n0 w), mul_nonneg (mul_nonneg (pow_nonneg c0 5) (n0 w)) t0]
    rw [castIdentity a (by norm_num), zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (c ^ 5 * ν w * (1 + t))]
  · have b := triImpl w
    rw [T.factorialBound T.he (T.up a) (by norm_num), map_zero, mul_zero, zero_add] at b
    rw [castIdentity a (by norm_num), zpow_neg_one, mul_inv_le_iff₀ t1]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (t * p ⁅e, w⁆ - c * ν w), mul_le_mul_of_nonneg_left (w1Impl a) t0,
      finsuppAntidiagIffDegree (i := 2) (j := 10) (by norm_num) s0, finsuppAntidiagIffDegree (i := 7) (j := 10) (by norm_num) (mul_nonneg t0 s0),
      mul_nonneg (pow_nonneg c0 10) s0, mul_nonneg (pow_nonneg c0 10) (mul_nonneg t0 s0)]
  · rw [zpow_zero, mul_one, ← hq]
    linarith [pow_le_pow_left₀ (q0 w) (finsuppStrictBound a).2 2, finsuppAntidiagIffDegree (i := 8) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b := w1Impl (v := ⁅f, w⁆) (by rw [T.totalDegreeIffEval a]; norm_num)
    rw [T.leibnizLieFactorialBoundEq a one_pos, one_smul] at b
    rw [castIdentity a one_ne_zero, zpow_one]
    linarith [pow_le_pow_left₀ (p0 w) (hi a one_pos) 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 _) (existsNumberFieldFinrank w) 2) (pow_nonneg c0 7),
      finsuppAntidiagIffDegree (i := 2) (j := 10) (by norm_num) s0, finsuppAntidiagIffDegree (i := 9) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b : p w * (1 + t) ≤ 6 * c ^ 3 * ν w := by linarith [w2Impl a, hi a two_pos, finsuppAntidiagIffDegree (i := 1) (j := 3) (by norm_num) (n0 w)]
    rw [castIdentity a two_ne_zero, zpow_ofNat]
    linarith [pow_le_pow_left₀ (by positivity) b 2, finsuppAntidiagIffDegree (i := 6) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]

end PureShimuraBounds.PolydiscPointCounting.EvalSubmoduleCondition
