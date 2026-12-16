import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas

theorem mulEqPow (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem valueNeZero (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem powEqI (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem isPrimitiveRoot {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem powIdentity_83 {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have M1Impl : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (isPrimitiveRoot p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [powEqI, ← mulEqPow (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem addEqInl (t0 : InlInrCondition_2) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : idealMvPowerSeries_2 g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : Pt g, (polynomialMvPolynomial τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * polynomialMvPolynomial τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have inlInr_2 : (N : ℚ) ≠ 0 := by positivity
  have submoduleMatrix : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem submoduleMatrixNeGt (t0 : InlInrCondition_2) {N : ℕ} (hN : 0 < N) {a b : idealMvPowerSeries_2 g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : Pt g) :
    (polynomialMvPolynomial τ fun i => (a i : ℚ) / N) = polynomialMvPolynomial τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := addEqInl t0 hN N h
  have submoduleMatrix : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, mulEqPow, one_mul]
theorem subDivisibility_4 {K : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition K A B) (a : idealMvPowerSeries_2 g → ℤ) (i : idealMvPowerSeries_2 g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem subDivisibility_9 {K : ℕ} {A : matrixSymplecticGroup g ℤ} (h : CoreCondition K A 1) (a : idealMvPowerSeries_2 g → ℤ) (i : idealMvPowerSeries_2 g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := subDivisibility_4 (coreCondition_4 h) a i
  rwa [one_mulVec] at this
theorem spanBoundIdentity_2 (M : ℕ) (τ : Pt g) (c : toLexInProof g M) : spanBound M τ c = polynomialMvPolynomial τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [spanBound]
theorem submoduleEqMul_2 (l : ℕ) (τ : Pt g) (a : LtImpl g) : submoduleInProof_74 (2 * l) τ a = polynomialMvPolynomial τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold submoduleInProof_74; congr 1; funext i; push_cast; ring

theorem powIdentity_1057 (t0 : InlInrCondition_2) {M : ℕ} (M0 : 0 < M) (c₀ : toLexInProof g M) {u : ℕ → matrixSymplecticGroup g ℤ}
    (hu : CoreCondition (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', SrcTgtCoreConditionToRData σ τ τ' u → spanBound M τ c₀ ≠ 0 →
      spanBound M τ' c₀ ≠ 0 ∧ (CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (detNeAlgebraMap l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * detNeAlgebraMap l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := addEqInl t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using subDivisibility_9 hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := powIdentity_83 M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, padicAlgCl_21, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← spanBoundIdentity_2] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (valueNeZero _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N inlInr_2 d a => ?_⟩
  · rw [spanBoundIdentity_2, submoduleMatrixNeGt t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := subDivisibility_9 h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [detNeAlgebraMap, detNeAlgebraMap, map_div₀, submoduleEqMul_2, submoduleEqMul_2, hκ (4 * l) N inlInr_2 (by convert d using 1; ring), e1, e2]
    field_simp

theorem coreCondition_34 {K : ℕ} {A : matrixSymplecticGroup g ℤ} (d : 4 ∣ K) (h : CoreCondition 4 A 1) (h' : CoreCondition K A 1 ∨ CoreCondition K A (-1)) :
    CoreCondition K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := coreCondition d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem matrixIdentity_107 (a2 : submoduleMatrix_4) (h4 : CoreConditionRingEquivCondition) (t0 : InlInrCondition_2) : SubringCoreConditionCondition := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ ofNatCond
  have c2 := coreCondition_34 (lv.2.1.mul_left 2) ofNatCond (coreCondition_27 lv hγ)
  obtain ⟨k, hk⟩ := powIdentity_1057 t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl ofNatCond)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l analyticAtInProof => ?_⟩
  · funext c
    rw [matrixIdentity_3, matrixIdentity_3, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, detNeAlgebraMap l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (coreCondition ⟨16 * l ^ 2, by ring⟩ c), one_mul, detNeAlgebraMap, detNeAlgebraMap, submoduleEqMul_2, submoduleEqMul_2,
      submoduleMatrixNeGt t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (subDivisibility_9 c a i)]

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
