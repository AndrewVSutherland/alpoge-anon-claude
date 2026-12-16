import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace aevalToRingHom_2

theorem pNeNatDegree {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have hcnImpl : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem distBound_4 {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 z1Impl z2Impl powMemAddSubmonoid α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : z1Impl ^ 8 = 1) (h2 : z2Impl ^ 8 = -1) (h3 : powMemAddSubmonoid ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L z1Impl * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L z2Impl * y 2) * (algebraMap k L powMemAddSubmonoid * y 3))
    (e2 : (algebraMap k L z2Impl * y 2) ^ 2 + (algebraMap k L powMemAddSubmonoid * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L z1Impl * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ IsOnQuadricPair δ β γ y := by
  refine ⟨α ^ 2 * z2Impl ^ 4 * z0 ^ 4, α * z2Impl * powMemAddSubmonoid * z0 ^ 6, -(α * z0 * z1Impl * z2Impl ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * z2Impl ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * z2Impl ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * z2Impl * powMemAddSubmonoid * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * z2Impl ^ 8 * powMemAddSubmonoid ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * z1Impl * z2Impl ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * z1Impl ^ 8 * (z2Impl ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L z2Impl) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [IsOnQuadricPair, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set finsuppStrictBound := algebraMap k L z0
    set w1Impl := algebraMap k L z1Impl
    set w2Impl := algebraMap k L z2Impl
    set submoduleExpSym := algebraMap k L powMemAddSubmonoid
    constructor
    · linear_combination (a ^ 2 * w2Impl ^ 4 * finsuppStrictBound ^ 4) * finsuppStrictBound ^ 6 * e1
        + (-(a ^ 2 * w2Impl ^ 4 * finsuppStrictBound ^ 4 * y 0 ^ 2) - a ^ 2 * finsuppStrictBound ^ 2 * w1Impl ^ 2 * w2Impl ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * finsuppStrictBound ^ 2 * w1Impl ^ 2 * w2Impl ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * w2Impl ^ 4 * finsuppStrictBound ^ 4) * w2Impl ^ 6) * e2
        + (a ^ 2 * w2Impl ^ 2 * submoduleExpSym ^ 2 * finsuppStrictBound ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * w2Impl ^ 4 * finsuppStrictBound ^ 4 * y 2 ^ 2 + a ^ 2 * w2Impl ^ 2 * submoduleExpSym ^ 2 * finsuppStrictBound ^ 4 * y 3 ^ 2) * H2

end aevalToRingHom_2

namespace aevalToRingHom_2

theorem sMemEval {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 p3Impl : Fin 4)
    (n1 : p1 ≠ 0) (n2Impl : p2 ≠ 0) (toNNRealSubmodule : p3Impl ≠ 0) (hNeInProof_7 : p1 ≠ p2) (hP1Distinct : p1 ≠ p3Impl) (hP2Distinct : p2 ≠ p3Impl)
    (z0 z1Impl z2Impl powMemAddSubmonoid α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : z1Impl ^ 8 = 1) (h2 : z2Impl ^ 8 = -1) (h3 : powMemAddSubmonoid ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L z1Impl * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L z2Impl * a p2) * (algebraMap k L powMemAddSubmonoid * a p3Impl))
    (e2 : (algebraMap k L z2Impl * a p2) ^ 2 + (algebraMap k L powMemAddSubmonoid * a p3Impl) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L z1Impl * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      IsOnQuadricPair δ β γ (a ∘ pairSwap j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have c3Impl : p3Impl = 1 ∨ p3Impl = 2 ∨ p3Impl = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases c3Impl with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 n2Impl toNNRealSubmodule hNeInProof_7 hP1Distinct hP2Distinct; decide)
    | (refine ⟨0, distBound_4 _ z0 z1Impl z2Impl powMemAddSubmonoid α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, distBound_4 _ z0 z1Impl powMemAddSubmonoid z2Impl α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, distBound_4 _ z0 z1Impl z2Impl powMemAddSubmonoid α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, distBound_4 _ z0 z1Impl powMemAddSubmonoid z2Impl α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, distBound_4 _ z0 z1Impl z2Impl powMemAddSubmonoid α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, distBound_4 _ z0 z1Impl powMemAddSubmonoid z2Impl α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [pairSwap, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 p3Impl : Fin 4) (hP0NeP1 : p0 ≠ p1) (hP0NeP2 : p0 ≠ p2) (hP0Distinct : p0 ≠ p3Impl) (hNeInProof_7 : p1 ≠ p2)
    (hP1Distinct : p1 ≠ p3Impl) (hP2Distinct : p2 ≠ p3Impl) (z0 z1Impl z2Impl powMemAddSubmonoid α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : z1Impl ^ 8 = 1) (h2 : z2Impl ^ 8 = -1) (h3 : powMemAddSubmonoid ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L z1Impl * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L z2Impl * a p2) * (algebraMap k L powMemAddSubmonoid * a p3Impl))
    (e2 : (algebraMap k L z2Impl * a p2) ^ 2 + (algebraMap k L powMemAddSubmonoid * a p3Impl) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L z1Impl * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      IsOnQuadricPair δ β γ (a ∘ pairSwap j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ p3Impl = 0 := by omega
  have g0Impl : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * z1Impl) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * z2Impl) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have continuousLinearMapInProof : (ω * powMemAddSubmonoid) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact sMemEval a p1 p2 p3Impl hP0NeP1.symm hP0NeP2.symm hP0Distinct.symm hNeInProof_7 hP1Distinct hP2Distinct z0 z1Impl z2Impl powMemAddSubmonoid α hα h0 h1 h2 h3
      e1 e2
  · exact sMemEval a p0 p2 p3Impl hP0NeP1 hNeInProof_7.symm hP1Distinct.symm hP0NeP2 hP0Distinct hP2Distinct z1Impl z0 z2Impl powMemAddSubmonoid α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact sMemEval a p3Impl p0 p1 hP2Distinct.symm hP0NeP2 hNeInProof_7 hP0Distinct.symm hP1Distinct.symm hP0NeP1 (ω * z2Impl) (ω * powMemAddSubmonoid) (ω * z0)
      (ω * z1Impl) α hα g2 continuousLinearMapInProof g0Impl g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact sMemEval a p2 p0 p1 hP2Distinct hP0Distinct hP1Distinct hP0NeP2.symm hNeInProof_7.symm hP0NeP1 (ω * powMemAddSubmonoid) (ω * z2Impl) (ω * z0)
      (ω * z1Impl) α hα continuousLinearMapInProof g2 g0Impl g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end aevalToRingHom_2

theorem aevalToRingHom_2 : SubMatrixLowRelEqCases := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := aevalToRingHom_2.pNeNatDegree ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := aevalToRingHom_2.pNeNatDegree ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨z1Impl, h1, rfl⟩ := aevalToRingHom_2.pNeNatDegree ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨z2Impl, h2, rfl⟩ := aevalToRingHom_2.pNeNatDegree ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨powMemAddSubmonoid, h3, rfl⟩ := aevalToRingHom_2.pNeNatDegree ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply aevalToRingHom_2.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 z1Impl z2Impl powMemAddSubmonoid α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end Arithmetic.PlaneOctic
