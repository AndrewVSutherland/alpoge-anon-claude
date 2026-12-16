import P.SiegelThetaBounds.WronskianDivisibility.AevalEqZeroOfDvdAevalEqZeroMulTwo
import P.SiegelModularVarieties.PureShimuraAssembly.EvalEqDerivative

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.PbImpl
open Matrix MvPolynomial PureShimura.H PureShimura.N PureShimura.N.LeOrderSmulMonomialOneEqTheory PureShimuraBounds.submoduleInProof_11.matrixInProof_59
open Finsupp (degree)
open SiegelModularVarieties.IntegralClosureBounds (PbImpl submoduleInProof_10)
open PureShimuraBounds.K (mulIdentity subgroupEquivEval sAImpl)
theorem zEqZero_18 (K : snocLast) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | mvPowerSeries_3 K D₀ ω}) :
    ∃ (T : ℂ →+ ℂ) (c : ℕ), c = Module.finrank ℚ K + 2 * D₀ ∧ (∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x) ∧
    (∀ D e ω z, D ≤ 2 ^ e → mvPowerSeries_3 K D₀ ω → mvPowerSeries_3 K D z → ∃ m : ℤ, (m : ℂ) = (D₀ * D : ℕ) * T (ω * z) ∧ |m| ≤ 2 ^ (c + 2 * e)) ∧
    0 < D₀ ∧ ∀ z ∈ K, (∀ ω, mvPowerSeries_3 K D₀ ω → T (ω * z) = 0) → z = 0 := by
  classical
  choose τ hτ using fun σ : K →ₐ[ℚ] ℂ => (SiegelModularVarieties.F.cardinalInProof K.toSubfield logLeFinrank).1 σ.toRingHom
  obtain ⟨T, hT⟩ : ∃ T : ℂ →+ ℂ, ∀ z, T z = ∑ σ, τ σ z := ⟨∑ σ, (τ σ).toAddMonoidHom, fun z => AddMonoidHom.finsetSum_apply _ _ _⟩
  have t1 : ∀ z : K, algebraMap ℚ ℂ (Algebra.trace ℚ K z) = T z := fun z =>
    (trace_eq_sum_embeddings ℂ).trans ((hT z).trans (Finset.sum_congr rfl fun σ _ => hτ σ z)).symm
  have t2 : ∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x := fun x z h => by simp only [hT, map_mul, h, Finset.sum_mul]
  refine ⟨T, Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀, by rw [AlgHom.card], t2, fun D e ω z l h h' => ?_, d0, fun z m h => ?_⟩
  · have s := h.mul h'
    have s' := (natCastMemIsIntegral (le_refl (D₀ * D))).mul s
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ)
      ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective (x := ⟨_, s'.1⟩)).1 s.2.1))
    have e1 : (m : ℂ) = T ((D₀ * D : ℕ) * (ω * z)) := by rw [← t1 ⟨_, s'.1⟩, ← hm]; simp
    refine ⟨m, by rw [e1, mul_comm, t2 _ _ fun τ => map_natCast τ _, mul_comm], ?_⟩
    have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => s'.2.2 (τ σ))
    rw [← hT, ← e1, Complex.norm_intCast, nsmul_eq_mul] at this
    have l2Impl := Nat.mul_le_mul (D₀.lt_two_pow_self).le l
    have expLeNorm : Fintype.card (K →ₐ[ℚ] ℂ) * (D₀ * D * (D₀ * D)) ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) :=
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul l2Impl l2Impl)).trans_eq (by ring)
    rw [Finset.card_univ] at this
    have logLeMul : |(m : ℝ)| ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) := this.trans (by exact_mod_cast expLeNorm)
    exact_mod_cast logLeMul
  · have k : ∀ y ∈ Submodule.span ℚ {ω | mvPowerSeries_3 K D₀ ω}, T (y * z) = 0 := fun y o => by
      induction o using Submodule.span_induction with
      | mem y o => exact h y o
      | zero => rw [zero_mul, map_zero]
      | add a b _ _ p q => rw [add_mul, map_add, p, q, add_zero]
      | smul a b _ p => rw [smul_mul_assoc, map_rat_smul, p, smul_zero]
    refine congrArg Subtype.val ((traceForm_nondegenerate ℚ K).1 ⟨z, m⟩ fun y => ?_)
    rw [Algebra.traceForm_apply, ← map_eq_zero (algebraMap ℚ ℂ), t1, mul_comm]
    exact k _ (hD _ y.2)
theorem sumEqZero_11 (K : snocLast) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | mvPowerSeries_3 K D₀ ω}) :
    ∃ c₀ : ℕ, c₀ = Module.finrank ℚ K + 2 * D₀ ∧ ∀ (ι E : Type) (s : Finset ι) (c : E → ι → ℂ) (b : E → ℂ) (D e m v : ℕ)
    (x : ι → ℂ), 0 < D → D ≤ 2 ^ e → s.card ≤ m → v = (2 * m + 2 * (c₀ + 2 * e)) * (m + 1) →
    (∀ α, mvPowerSeries_3 K D (b α) ∧ ∀ i ∈ s, mvPowerSeries_3 K D (c α i)) → (∀ i (τ : ℂ ≃+* ℂ), τ (x i) = x i) → (∀ α, b α + ∑ i ∈ s, x i * c α i = 0) →
    ∃ (Δ : ℕ) (X : ι → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ v ∧ (∀ i ∈ s, |X i| ≤ 2 ^ v) ∧ ∀ α, Δ * b α + ∑ i ∈ s, X i * c α i = 0 := by
  obtain ⟨T, c₀, e₀, t1, t2, -, t3Impl⟩ := zEqZero_18 K d0 hD
  refine ⟨c₀, e₀, fun ι E s c b D e m v x p l hm hvImpl h hx hs => ?_⟩
  choose b' b1Impl b2Impl using fun a : E × {ω // mvPowerSeries_3 K D₀ ω} => t2 D e _ _ l a.2.2 (h a.1).1.existsCharZeroIsAlgClosed
  choose c' c1 c2 using fun (a : E × {ω // mvPowerSeries_3 K D₀ ω}) (i : s) => t2 D e _ _ l a.2.2 ((h a.1).2 i i.2)
  have k : ∀ (y : ι → ℂ) (δ : ℂ), (∀ i (τ : ℂ ≃+* ℂ), τ (y i) = y i) → (∀ τ : ℂ ≃+* ℂ, τ δ = δ) → ∀ a,
      ∑ i : s, c' a i * y i - δ * b' a = (D₀ * D : ℕ) * T (a.2 * (δ * b a.1 + ∑ i ∈ s, y i * c a.1 i)) := fun y δ h1 h2 a => by
    rw [b1Impl, mul_neg, map_neg, mul_add, map_add, mul_comm δ (b _), ← mul_assoc a.2.1, t1 _ _ h2, Finset.mul_sum, map_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_coe_sort s, Finset.sum_congr rfl fun i _ => show c' a i * y i =
        (D₀ * D : ℕ) * T (a.2 * (y i * c a.1 i)) by rw [c1, mul_comm (y i), ← mul_assoc a.2.1, t1 _ _ (h1 i), mul_assoc]]
    ring
  obtain ⟨Δ, X, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := cardFactorial_4 c' b' (by simpa using hm) (fun a => ⟨b2Impl a, c2 a⟩) (fun i => x i) fun a => by
    have := k x 1 hx (fun τ => map_one τ) a
    rwa [one_mul, one_mul, hs, mul_zero, map_zero, mul_zero, sub_eq_zero] at this
  obtain ⟨X', hX⟩ : ∃ X' : ι → ℤ, ∀ i : s, X' i = X i := ⟨_, Subtype.val_injective.extend_apply X 0⟩
  refine ⟨Δ, X', x1, by rw [hvImpl]; exact x2Impl, fun i m => by rw [hvImpl, hX ⟨i, m⟩]; exact powBoundInProof_2 _,
    fun α => t3Impl _ (add_mem (mul_mem (natCast_mem K _) (h α).1.1)
    (sum_mem fun i m => mul_mem (intCast_mem K _) ((h α).2 i m).1)) fun ω o => ?_⟩
  have := k (fun i => X' i) Δ (fun i τ => map_intCast τ _) (fun τ => map_natCast τ _) (α, ⟨ω, o⟩)
  simp only [hX] at this
  rw [sub_eq_zero.2 (by exact_mod_cast powBoundInProof_8 _)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.mul_pos d0 p).ne')
theorem submoduleInProof_460 : PureShimuraBounds.submoduleInProof_11.FiniteDimensionalMatrixCondition := fun r₀ K r b ⟨_, k1Impl, d₀, k2Impl, k3, k4⟩ l => by
  have : mulIdentity (sAImpl b) (Module.finrank ℚ K) 0 := ⟨k1Impl⟩
  have : mulIdentity (sAImpl b) d₀ 0 := ⟨k2Impl⟩
  have : mulIdentity (sAImpl b) r 0 := ⟨l⟩
  obtain ⟨c₀, e₀, smImpl⟩ := sumEqZero_11 K k3 k4
  have : mulIdentity (sAImpl b) c₀ 2 := ⟨e₀ ▸ subgroupEquivEval _ _ _⟩
  clear e₀
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have : mulIdentity (sAImpl b) n 0 := ⟨by rw [← hn, AlgHom.card]; exact k1Impl⟩
  have pm : MvPolynomialMulIdentityCondition (sAImpl b) 8 m := by
    rw [hm]
    repeat' with_reducible first
      | exact MvPolynomialMulIdentityCondition.const (subgroupEquivEval _ _ _) | exact MvPolynomialMulIdentityCondition.idImpl | apply MvPolynomialMulIdentityCondition.add | apply MvPolynomialMulIdentityCondition.mul | refine MvPolynomialMulIdentityCondition.pow ?_ (subgroupEquivEval _ _ _)
  obtain ⟨c, _, hc⟩ : MulIdentityMvPolynomialCondition (sAImpl b) 28 fun W =>
      m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := MvPolynomialMulIdentityCondition.ex (by
    repeat' with_reducible first
      | exact pm.up (by decide) | exact MvPolynomialMulIdentityCondition.const (subgroupEquivEval _ _ _) | exact MvPolynomialMulIdentityCondition.idImpl | apply MvPolynomialMulIdentityCondition.add | apply MvPolynomialMulIdentityCondition.mul | refine MvPolynomialMulIdentityCondition.pow ?_ (nb _ _ _))
  refine ⟨c + n, subgroupEquivEval (sAImpl b) _ 30, fun A _ _ N R ι t f j d M H p h p1 p2 p3Impl primrecGtPair => ?_⟩
  obtain ⟨D₁, D0Impl, D1, hD⟩ := powPos h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have jt := fun a => idealDegree (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, q1Impl, q2Impl, q3Impl⟩ := cardEqCoeff K (fun a e ν w l => (jt a e ν w l).1) ⟨p1, rfl, p3Impl⟩ primrecGtPair
  rw [hn] at q1Impl
  have w2Impl : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ w2Impl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at q1Impl d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (ixImpl r j D).card ≤ m W := by
    rw [hm]; exact cardEqPts.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := smImpl _ (ι × {w : List (Fin N) // w.length ≤ M}) (ixImpl r j D)
    (fun a i => R.supportMemIdeal a.2 (optionEquivLeftEqZero t i.2 * f a.1 ^ i.1)) (fun a => R.supportMemIdeal a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (jt a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (jt a.1 _ _ _ a.2.2).le p0 (by
      have := (degreeIff_4.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (degreeIff_4.1 k).1
      omega)⟩) (fun i => q2Impl _ _) fun a => by
      have := q3Impl a.1 _ a.2.2
      rw [q1Impl.eq, polynomialEqSum] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y x2Impl powBoundInProof_2
  have k := polynomialInProof_43 (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), submodulePolynomial_4 (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.aevalIdentity_45, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast x2Impl) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (powBoundInProof_2 i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.supportMemIdeal w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.supportMemIdeal w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, elimIdentity_2, _root_.map_smul, ← elimIdentity_2, smul_eq_mul]
  have valuePos_6 : Δ * R.supportMemIdeal w (f a ^ D) + ∑ i ∈ ixImpl r j D, X i * R.supportMemIdeal w (optionEquivLeftEqZero t i.2 * f a ^ i.1) = 0 := powBoundInProof_8 (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), polynomialEqSum, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← valuePos_6, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (degreeIff_4.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring
end PureShimura.HeckeWronskians.PbImpl
