import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree
import P.NumberFieldHouses.HouseAndTraceBounds.ElimIdentity

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial IdealsHouseEqSupTheory

theorem eqZeroOrPosLow : ArithmeticAllDegreesFormCondition_50 := by
  intro hPolynomialMembership F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := hPolynomialMembership F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hL0Impl : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [hL0Impl], by simp [hL0Impl], fun i _ => by simp [hL0Impl]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, supportHouseEqZero] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.supportMemIdeal '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have matrixInProof_954 : ∀ i, N.supportMemIdeal i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [elimIdentity_2 N i, hH i]; simp only [hai]
  have hByIdentity_23 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have hk2Impl : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have hcomapInProof_2 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have expInProof_149 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have hptImpl : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have hGT : ∀ i, i ≠ i₁ → N.supportMemIdeal i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact aevalMemIdeal_2 (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hByIdentity_23)) 2).trans
        (powBoundInProof_250 I L)
    have h4 : N.supportMemIdeal i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [matrixInProof_954 i, hptImpl, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have hAddLeX : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => idealSpan_13 _ (hx j).2.1
  have hH2 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.hTotalDegreeLtM i).1 μ hμ]; simp
  have hCoeffEqZero : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra hNeInProof
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => hNeInProof (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have h6Impl := (N.hTotalDegreeLtM i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have hHc : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aevalIdeal x hAddLeX _ (pderivIdeal _ (hH2 i) j)
  have hMvPolynomialEqBy_3 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have hPowIdentity_32 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem hMvPolynomialEqBy_3) m
  have ha2Impl : a i₂ ≠ 0 := by
    rw [hai]; exact zNeZero _ (Real.exp A) (Real.exp_pos A) fun w => (N.hExpBound_3 w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ ha2Impl, mul_one]
  have factInProof_2 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ ha2Impl, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have ncardInProof_5 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hcomapInProof_2 j]; ring
    rw [hT i, hsum, hS i, hcomapInProof_2 i]; ring
  have hsum2 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, hOneBound_42, hAddEqAddBound_2, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have hJImpl : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.supportMemIdeal i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨ht1Impl, hEMembership_3, hBGtIdentity, hRStrictBound_2, hSubringMembership_2, frameInProof_4, hFrameExpBound⟩ := expBound_51 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at ht1Impl hEMembership_3 hBGtIdentity hRStrictBound_2
  rw [← hρ] at hRStrictBound_2
  have ht0Impl : 0 ≤ t := by rw [ht]; positivity
  have kInProof : 0 ≤ ρ := by rw [hρ]; positivity
  have hE0 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hIntegrableGtMul_2 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have isIntegralInProof_181 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, supportHouse_3 ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have isPrimeMemOrMem : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact houseLeR _ _ fun w => (N.hExpBound_3 w).2
    · rw [hai]; exact (N.leSupMemUnivLe j hj).trans (by linarith [Real.exp_pos A])
  have hHouseIdentity_4 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.leSupMemUnivLe j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact houseBound_12 _ _ (Real.exp_pos A) fun w => (N.hExpBound_3 w).1
  have residueEqZero_2 : ∀ i j, supportHouse_3 ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact supportHouseLeExp_5 ℓ β t m x (H i) j ht0Impl ht1Impl hxn (hH2 i) (hCoeffEqZero i) (hHc i)
  have hSupportHouseEqBy : ∀ j, supportHouse_3 ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := subLeAdd_2 ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := subLeAdd_2 ℓ (X j) (C (a j) * X i₁)
    have h3 := mulBoundInProof_10 ℓ (C (a j)) (X i₁)
    rw [supportHouseEqExp] at h2; rw [supportHouseEqHouse, supportHouseEqExp] at h3
    have h4 := mul_le_mul_of_nonneg_right (isPrimeMemOrMem j) hE0
    linarith [hxn j]
  have hknImpl : ∀ j, supportHouse_3 ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := subLeAdd_2 ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := subLeAdd_2 ℓ (X j) (x j)
    have h3 := mulBoundInProof_10 ℓ (C (a j)) (x i₁)
    rw [supportHouseEqExp] at h2; rw [supportHouseEqHouse] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have hSupportHouseEqBy_2 : ∀ j, supportHouse_3 ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (isPrimeMemOrMem j) ht0Impl
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, isIntegralInProof_181]; ring
    linarith [hknImpl j]
  have isNilpotentInProof_21 : supportHouse_3 ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, supportHouse_3 ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (mulBoundInProof_10 ℓ _ _).trans ?_
      rw [supportHouseEqHouse]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (isPrimeMemOrMem j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, hIntegrableGtMul_2, mul_one]
      exact mul_le_mul (residueEqZero_2 i₂ j) h1 (house_nonneg _) kInProof
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hunImpl : supportHouse_3 ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have hz0Impl : 0 ≤ supportHouse_3 ℓ ε := valueNonneg_41 ℓ ε
    have hz1Impl : supportHouse_3 ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, supportHouse_3 ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (supportHouse_3 ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, supportHouse_3 ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg hz0Impl n
      have hp : 0 ≤ supportHouse_3 ℓ ε ^ m := pow_nonneg hz0Impl m
      nlinarith
    calc supportHouse_3 ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ supportHouse_3 ℓ (C (a i₂)⁻¹) * supportHouse_3 ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          mulBoundInProof_10 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [supportHouseEqHouse]
          refine mul_le_mul hinv ?_ (valueNonneg_41 ℓ _) (by positivity)
          refine (sumBound_13 ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← unfoldSupportNegEq ℓ ε]
          exact powBoundInProof_62 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := addBound_36 ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [supportHouseEqHouse] at h1
    have h2 : supportHouse_3 ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundInProof_10 ℓ _ _).trans
        (by rw [supportHouseEqHouse]; exact mul_le_mul (residueEqZero_2 i j) (isPrimeMemOrMem j) (house_nonneg _) kInProof))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := hHouseIdentity_4 i hi
    linarith
  have hqnImpl : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := mulBoundInProof_10 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) hunImpl (valueNonneg_41 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, hIntegrableGtMul_2] at h2
    linarith
  have hTn : supportHouse_3 ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := addBound_36 ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : supportHouse_3 ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundInProof_10 ℓ _ _).trans
        (mul_le_mul (residueEqZero_2 i₂ j) (hSupportHouseEqBy j) (valueNonneg_41 ℓ _) kInProof))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right frameInProof_4 hE0]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right hRStrictBound_2 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [hSupportHouseEqBy i₂]
  have hSupportHouseEqBy_3 : ∀ i, i ≠ i₁ → i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 hi2Impl
    rw [hΓ i hi1 hi2Impl]
    have h1 := addBound_36 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, supportHouse_3 ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := subLeAdd_2 ℓ (e i j) (q i * e i₂ j)
      have h5 := mulBoundInProof_10 ℓ (q i) (e i₂ j)
      have h6Impl := mul_le_mul (hqnImpl i hi2Impl) (residueEqZero_2 i₂ j) (valueNonneg_41 ℓ _) zero_le_one
      linarith [residueEqZero_2 i j]
    have h2 : supportHouse_3 ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundInProof_10 ℓ _ _).trans
        (mul_le_mul (hc j) (hSupportHouseEqBy_2 j) (valueNonneg_41 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := hknImpl i
    have h4 := mul_le_mul_of_nonneg_right (hHouseIdentity_4 i hi2Impl) ht0Impl
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right hRStrictBound_2 hE0
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.supportMemIdeal i₁ = -δ i₁ := by
        rw [hOneBound_42, matrixInProof_954 i₁, expInProof_149, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (hByIdentity_23 i₁)
    · rw [hAddEqAddBound_2, ← neg_sub]; exact neg_mem (hGT i₂ h12.symm)
    · by_cases hi2Impl : i = i₂
      · rw [hi2Impl, hAddEqAddBound_2, ← neg_sub]; exact hJImpl (neg_mem (hGT i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, factInProof_2]; ring
        have hidImpl : Γ i - N.supportMemIdeal i = -(N.supportMemIdeal i - T i) + q i * (N.supportMemIdeal i₂ - T i₂) - q i * N.supportMemIdeal i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi hi2Impl, hsum2 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * ncardInProof_5 i + q i * ncardInProof_5 i₂ + q i * hk2Impl +
            w * hq'
        rw [hidImpl]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (hJImpl (neg_mem (hGT i hi)))
          (hJImpl (Ideal.mul_mem_left _ _ (hGT i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hPowIdentity_32)))
  · rw [hOneBound_42]; linarith [hxn i₁]
  · rw [hAddEqAddBound_2]; exact hTn
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, hOneBound_42]; linarith [hxn i₁]
    · exact hSupportHouseEqBy_3 i hi1 hi


end Arithmetic.AllDegreesForm
