import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Arithmetic.D Arithmetic.D.PhaseSurjectiveSurjectivePhaseData Arithmetic.D.PairFilterLogUpdateCommData

variable {F : Type} [Field F] [NumberField F]

theorem supportHouseLeSupport_3 (p : subringInProof_4 F) (m : F) (j c : ℕ) :
    supportHouse_6 (MvPolynomial.C (m ^ c) * subringInProof_72 m (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [mvPolynomialEqSupport_7]
  refine (supportHouseBound_40 _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (supportHouseBound_24 _ _).trans ?_
  rw [MvPolynomial.C_apply, supportHouseEqHouse_10]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (supportHouseBound_24 _ _).trans ?_
  have h1 := (supportHouseBound_37 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (supportHouseNonneg_4 _) (supportHouseLeAdd_3 j) _)
  have h2 : supportHouse_6 ((MvPolynomial.X 1 : subringInProof_4 F) ^ e 1) ≤ 1 :=
    (supportHouseBound_37 _ _).trans (by rw [supportHouseEqOne_3, one_pow])
  calc supportHouse_6 ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        supportHouse_6 ((MvPolynomial.X 1 : subringInProof_4 F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (supportHouseNonneg_4 _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem mvPolynomialMembership_34 (p : subringInProof_4 F) (m : 𝓞 F) (j c : ℕ)
    (hint : ∀ e ∈ p.support, (m : F) * p.coeff e ∈ (algebraMap (𝓞 F) F).range)
    (hpos : ∀ e ∈ p.support, 1 ≤ e 0 + e 1 + c) :
    MvPolynomial.C ((m : F) ^ c) * subringInProof_72 (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [mvPolynomialEqSupport_7]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := RingHom.mem_range.1 (hint e he)
    obtain ⟨k, hk⟩ : ∃ k, e 0 + e 1 + c = k + 1 := ⟨e 0 + e 1 + c - 1, by have := hpos e he; omega⟩
    refine ⟨MvPolynomial.C (y * m ^ k), ?_⟩
    rw [MvPolynomial.map_C, map_mul, map_pow, hy, hk, pow_succ]
    congr 1
    change (m : F) * p.coeff e * (m : F) ^ k = p.coeff e * ((m : F) ^ k * (m : F))
    ring
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem logLeAdd_15 {p : subringInProof_4 F} {n : ℕ} (hp : p.IsHomogeneous n) (m : F) (j c : ℕ)
    (hnc : 1 ≤ n + c) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hm : Real.log (max 1 (house m)) ≤ B)
    (hpmImpl : ∀ e, Real.log (max 1 (house (m * p.coeff e))) ≤ B) (hj : Real.log (1 + j) ≤ ℓ) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C (m ^ c) * subringInProof_72 m (j : F) p).coeff e'))) ≤
      n + (n + c) * B + n * ℓ := by
  have hmBImpl : house m ≤ Real.exp B := houseLeExp_2 hm
  have hExpEqLogLeIffLeExp_4 : 1 + (j : ℝ) ≤ Real.exp ℓ := (Real.log_le_iff_le_exp (by positivity)).1 hj
  have htermImpl : ∀ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((n + c) * B + n * ℓ) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [finsuppEqAdd_2] at hw
    rw [hw]
    obtain ⟨k, hk⟩ : ∃ k, n + c = k + 1 := ⟨n + c - 1, by omega⟩
    have h1 : house (p.coeff e * m ^ (n + c)) ≤ Real.exp B ^ (n + c) := by
      rw [hk, pow_succ, pow_succ, show p.coeff e * (m ^ k * m) = (m * p.coeff e) * m ^ k by ring]
      calc house ((m * p.coeff e) * m ^ k) ≤ house (m * p.coeff e) * house (m ^ k) := house_mul_le _ _
        _ ≤ Real.exp B * Real.exp B ^ k :=
            mul_le_mul (houseLeExp_2 (hpmImpl e)) ((house_pow _ _).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hmBImpl _)) (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp B ^ k * Real.exp B := mul_comm _ _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ e 0 := pow_le_pow_left₀ (by positivity) hExpEqLogLeIffLeExp_4 _
        _ ≤ Real.exp ℓ ^ n := pow_le_pow_right₀ (Real.one_le_exp hℓ) (by omega)
    calc house (p.coeff e * m ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ Real.exp B ^ (n + c) * Real.exp ℓ ^ n := mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = Real.exp ((n + c) * B + n * ℓ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := supportHouseLeSupport_3 p m j c
  have hcard := supportLeAdd hp
  have hT : 0 ≤ (n : ℝ) + (n + c) * B + n * ℓ := by positivity
  refine logLeB_2 hT ?_
  refine (houseLeSupportHouse_6 _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((n + c) * B + n * ℓ) := Finset.sum_le_sum htermImpl
    _ = p.support.card * Real.exp ((n + c) * B + n * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((n + c) * B + n * ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (n + c) * B + n * ℓ) := by rw [← Real.exp_add]; ring_nf

end Arithmetic.AllDegreesForm
