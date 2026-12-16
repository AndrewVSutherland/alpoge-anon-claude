import P.NumberFieldHouses.PlaneModels.TermNatDegreeC
import P.NumberFieldHouses.PlaneModels.SupportHouse

noncomputable section
namespace Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
open NumberField Polynomial PlaneModel

variable {K : Type} [Field K] [NumberField K]

theorem supportHouseEqHouse_18 (r : 𝓞 K) : supportHouse (C (C r)) = house (r : K) := by
  rw [supportHouseEqSupport]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem supportHouseLeOne_11 : supportHouse (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [supportHouse, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem supportHouseLeOne_10 : supportHouse (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [supportHouseEqSupport]
  simp [house]

theorem supportHouseBound_3 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    supportHouse (∑ i ∈ s, F i) ≤ ∑ i ∈ s, supportHouse (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouse]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportHouseBound_2 _ _).trans (by linarith)

theorem supportHouseLePow_7 {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : supportHouse P ≤ B) (n : ℕ) :
    supportHouse (P ^ n) ≤ B ^ n :=
  (supportHouseLeMax P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem houseEqC (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem supportLePow_3 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ finsuppAntidiagIffDegree ∈ G.support, finsuppAntidiagIffDegree 0 ≤ δ ∧ finsuppAntidiagIffDegree 1 ≤ δ := by
    intro finsuppAntidiagIffDegree hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun finsuppAntidiagIffDegree ↦ (finsuppAntidiagIffDegree 0, finsuppAntidiagIffDegree 1)) ?_ ?_
        · intro finsuppAntidiagIffDegree hmo
          have := hle finsuppAntidiagIffDegree hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem houseLeSupportHouse_3 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (hNatDegreeBound_2 : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (hE1 : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((supportMonomial_22 G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      supportHouse (mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with denInProof_12
  set a : 𝓞 K := (supportMonomial_22 G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans hNatDegreeBound_2
  have hD1 : 1 ≤ D := by rw [denInProof_12]; linarith
  have hByIdentity_215 : (κ : ℝ) ≤ D := by
    rw [denInProof_12]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans hNatDegreeBound_2
    linarith
  have hNormLeD : (δ : ℝ) ≤ D := by rw [denInProof_12]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [denInProof_12]; exact_mod_cast supportLePow_3 G₀ (hG.trans hNatDegreeBound_2)
  have hAdjoinMembership : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have hWittVectorGt : 1 ≤ E * D ^ (δ + 2) := by nlinarith [hAdjoinMembership (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hB2 : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hbal : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, supportMonomial_22, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have isPrimeMemOrMem : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have htermImpl : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := addBound_46 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using houseEqC (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hByIdentity_215 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum htermImpl
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨isPrimeMemOrMem.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, supportHouse (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [supportHouseEqHouse_18]; exact hE d
  have hA : supportHouse (C (C a)) ≤ E * D ^ (δ + 2) := by rw [supportHouseEqHouse_18]; exact isPrimeMemOrMem
  have hκs : supportHouse (C (C (κ : 𝓞 K))) ≤ D := by rw [supportHouseEqHouse_18, houseEqC]; exact hByIdentity_215
  have hSupportHouseIdentity_4 : ∀ r : 𝓞 K, supportHouse (C (C r * X)) ≤ supportHouse (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (supportHouseBound _ _).trans ?_
    nlinarith [supportHouseLeOne_10 (K := K), supportHouseNonneg (C (C r))]
  have hSupportHouseEqBy_5 : supportHouse (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (supportHouseBound _ _).trans ?_
    nlinarith [supportHouseLeOne_11 (K := K), supportHouseNonneg (C (C (κ : 𝓞 K)))]
  have hlinImpl : supportHouse (natDegreeNeEval a κ) ≤ B := by
    rw [natDegreeNeEval]
    refine (supportHouseBound_2 _ _).trans ?_
    have h1 := (hSupportHouseIdentity_4 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, supportHouse ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using supportHouseLePow_7 le_rfl supportHouseLeOne_11 n
  have htail : ∀ p, supportHouse (computableGtTail a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (supportHouseBound_3 _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (supportHouseBound _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (supportHouseLePow_7 hB1 hlinImpl i)
                    (supportHouseLePow_7 hB1 (hSupportHouseEqBy_5.trans hbal) _) (supportHouseNonneg _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htermImpl : ∀ d ∈ G₀.support, supportHouse (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := addBound_46 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (supportHouseBound _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (supportHouseNonneg _)).trans ?_
      rw [mul_one]
      refine (supportHouseBound _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (supportHouseBound _ _) (supportHouseNonneg _)).trans ?_
      have h1 := supportHouseLePow_7 hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := supportHouseLePow_7 hB1 hlinImpl (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc supportHouse (C (C (G₀.coeff d))) * supportHouse (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            supportHouse (natDegreeNeEval a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (supportHouseNonneg _) (by linarith)) h2 (supportHouseNonneg _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (supportHouseBound _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (supportHouseNonneg _)).trans ?_
      rw [mul_one]
      refine (supportHouseBound _ _).trans ?_
      have hd0Impl : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc supportHouse (C (C (G₀.coeff d) * X)) * supportHouse (computableGtTail a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((hSupportHouseIdentity_4 _).trans (hc d)) ((htail _).trans ?_) (supportHouseNonneg _) (by linarith)
            exact mul_le_mul hd0Impl (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : supportHouse (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (supportHouseBound_3 _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum htermImpl
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNormLeD (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [hWittVectorGt]
      _ = B ^ (2 * δ + 1) := by ring
  rw [mvPolynomialDvdAeval]
  refine (supportHouseBound_2 _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right hB2 (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
