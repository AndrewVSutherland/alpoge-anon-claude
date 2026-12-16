import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace ToEmbeddingApplyDecayTheory

theorem hcMulLeMulOfNonnegRight {g : ℕ} {c c' : ℝ} {τ : Pt g} (h : MatrixIsSymmHermiteHermiteData c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    MatrixIsSymmHermiteHermiteData c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem singleLeSumMemUniv {g : ℕ} {c : ℝ} {τ : Pt g} (h : MatrixIsSymmHermiteHermiteData c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ relBoundArithmeticAction τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ relBoundArithmeticAction τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem valInProof_4 {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |aevalEqZero_2 S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [aevalEqZero_2, hB, h]

end ToEmbeddingApplyDecayTheory

open ToEmbeddingApplyDecayTheory in
theorem hbaseTransLe (cInProof_4 : TendstoFilterCondition) (mvPolynomialInProof_11 : mvPolynomialInProof_18) (submoduleMatrix_227 : submoduleMatrix_4) : ExpSpanBoundCondition := by
  intro g M 𝒯 hlv
  obtain ⟨hM0Impl, -, c, c', η, hValueNonneg_36, hCInProof_5, -, hred, -, hbase⟩ := hlv
  have hc0 : 0 < c := hValueNonneg_36.trans_le hCInProof_5
  obtain ⟨C, δ, hδ, hdec⟩ := hbase.decay
  obtain ⟨c'', hCMvPolynomial, hS⟩ := mvPolynomialInProof_11 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have hK1Nonneg : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  set σ := arithmeticActionImpl γ.1 τ with hσ
  have hσ' : MatrixIsSymmHermiteHermiteData c' σ := hcMulLeMulOfNonnegRight hγ hCInProof_5 hValueNonneg_36.le
  obtain ⟨⟨i₀, hi₀⟩, sizesInProof_6, hdT⟩ := hdec σ hσ'
  obtain ⟨π, ζ, hζ, numberFieldHouse_2, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, hDifferentiableOnEqBy⟩ := hmono τ hτ
  have hSpanBoundIdentity : ∀ i, spanBound M σ (π i) = s * ζ i * spanBound M τ i := hDifferentiableOnEqBy
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖spanBound M σ‖ ≤ ‖s‖ * ‖spanBound M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : spanBound M σ j = s * ζ (π.symm j) * spanBound M τ (π.symm j) := by
      rw [← hDifferentiableOnEqBy, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (spanBound M τ) _) (norm_nonneg _)
  have hCLeHi : ‖aevalIdentity_3 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖aevalIdentity_3 M T τ‖ := by
    simp only [aevalIdentity_3, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [hSpanBoundIdentity, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := hdT _ (numberFieldHouse_2 T hT)
  have hCardIdentity_20 : δ ≤ ‖spanBound M σ‖ := hi₀.trans (norm_le_pi_norm (spanBound M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (sizesInProof_6 i₀))
  set t := relBoundArithmeticAction σ with ht
  have htsImpl : (∑ i, (σ i i).im) = t := rfl
  rw [htsImpl] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have k1Impl : δ ^ N ≤ (‖s‖ * ‖spanBound M τ‖) ^ N := pow_le_pow_left₀ hδ.le (hCardIdentity_20.trans hn) N
    have k2Impl : Real.exp (-Y) * (‖s‖ * ‖spanBound M τ‖) ^ N ≤ ‖aevalIdentity_3 M (T.map π.toEmbedding) σ‖ := by
      rw [hCLeHi]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖spanBound M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖spanBound M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖aevalIdentity_3 M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖spanBound M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left k1Impl (Real.exp_pos _).le
      _ ≤ _ := k2Impl
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have x2Impl : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := x2Impl
  have e3Impl : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have e4 : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) e3Impl
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have k1Impl : |(ofRealIdentity σ + aevalEqZero_2 (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ hCMvPolynomial, mul_comm]
      exact hS2 i j
    have k2Impl : |aevalEqZero_2 (σ.map im) i j| ≤ t / c :=
      valInProof_4 _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact singleLeSumMemUniv hγ hc0 a b) i j
    have k3 : |ofRealIdentity σ i j| ≤ |(ofRealIdentity σ + aevalEqZero_2 (σ.map im)) i j| + |aevalEqZero_2 (σ.map im) i j| := by
      have := abs_sub (ofRealIdentity σ i j + aevalEqZero_2 (σ.map im) i j) (aevalEqZero_2 (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have k4 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have k5 : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have k6 : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end SiegelModularVarieties
