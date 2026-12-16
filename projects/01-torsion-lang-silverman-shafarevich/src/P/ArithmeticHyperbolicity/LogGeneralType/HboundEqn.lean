import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomial2

noncomputable section

open MvPolynomial Arithmetic.Hyperbolic.DualSubfieldTheory

namespace Arithmetic.Hyperbolic.Log.DualSubfieldTheory

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}

theorem subalgebraMetric_3 {M : ℕ} {x : Fin (M + 1) → K} {C : Pair (M + 1) n}
    {u : ConeNumPolynomialNumData C Z} (hbal : MvPolynomialPolynomialCondition_3) (hL : PolynomialMvPolynomialCondition_18 x ξ t Δ u) {m : ℕ}
    (c : Fin m → ℂ) (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.pts,
      ‖∑ a, c a * toAffinePoint_14 p (F a)‖ ^ 2 * detIdentity (Z.matrixIdentity_3 u.num 1 p) ^ E ≤ B * (1 + detIdentity p.1) ^ j)
    (a : Fin m) : WittVectorMvPolynomialCondition k x ξ E j (subalgebraMetric ξ t (F a)) := by
  obtain ⟨hZImpl, hX⟩ := hL
  choose X hXval_2 hXval using hX
  intro b
  have symplecticGroupInProof_20 := hbal k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * mvPolynomialInProof_519 l ^ j)) (B * ((n : ℝ) + 1) ^ j) hZImpl hc ?_ a
  · refine dominatesInProof_2 (pow_ne_zero E (aevalNeZero_33 hZImpl)) ?_
    have hg : (fun l => subalgebraMetric ξ t (Polynomial.C (Δ ^ E * mvPolynomialInProof_519 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [polynomialEqMvPolynomial_2, map_mul, map_pow, map_pow, aevalMvPolynomial_9]
    have hf : subalgebraMetric ξ t (F a * X b ^ E) = subalgebraMetric ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← subalgebraMetricIdentity, map_mul, map_pow, subalgebraMetricIdentity, subalgebraMetricIdentity, hXval b]
      ring
    rw [hg, hf] at symplecticGroupInProof_20
    exact symplecticGroupInProof_20
  · intro p hp
    set D := eval p.1 Z.metricStrictBound
    have hD : D ≠ 0 := hp.2
    have hUnderIdentity : toAffinePoint_14 p (X b) = Z.matrixIdentity_3 u.num 1 p b * D := by
      rw [derivationIdentity_3, ← hXval_2 b]
      simp only [UniformlyEncardCondition.matrixIdentity_3, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * derivationInProof_2 (polynomialMvPolynomial_8 (F a * X b ^ E)) p =
        (∑ a, c a * toAffinePoint_14 p (F a)) * (Z.matrixIdentity_3 u.num 1 p b * D) ^ E := by
      simp only [← derivationIdentity_3, map_mul, map_pow, hUnderIdentity, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => derivationInProof_2 (polynomialMvPolynomial_8 (Polynomial.C (Δ ^ E * mvPolynomialInProof_519 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← derivationIdentity_3, polynomialEqEval_7, map_mul, map_pow, map_pow, ← hZImpl.1, map_mul, map_pow,
        map_pow, evalAlgebraMapInProof_2]
    rw [hsum, hG]
    set σ := ∑ a, c a * toAffinePoint_14 p (F a)
    set Y := Z.matrixIdentity_3 u.num 1 p
    have hn : detIdentity (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [detIdentity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have hYbEqLam : ‖Y b‖ ^ 2 ≤ detIdentity Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have hpos : 0 < (1 + detIdentity p.1) ^ j := by
      have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + detIdentity p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * detIdentity Y ^ E := by
        have : 0 ≤ detIdentity Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith [hb p hp]
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * detIdentity Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hYbEqLam E) (by positivity)
        _ ≤ B * (1 + detIdentity p.1) ^ j := hb p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (detIdentityCons p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end Arithmetic.Hyperbolic.Log.DualSubfieldTheory

namespace Arithmetic.Hyperbolic.Log

open DualSubfieldTheory in
theorem hboundEqn : AbcRelativeFixedDegreeCondition := by
  intro hbal k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, modMonomialInProof, hFc⟩ := coeffEqZero_11 k S
  have hZImpl := hL.1
  set d := Z.eqn.natDegree
  have hdegImpl : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, subalgebraMetric ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact hdegImpl i a
    by_contra hNeInProof
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt hNeInProof).2 (Polynomial.mem_degreeLT.1 hQ')
    exact hNeInProof (qEqZero_17 hZImpl hlt h0)
  have hspanImpl : ∀ i, S i ∈ Submodule.span ℂ (polynomialMvPolynomial_8 '' A) := by
    intro i
    rw [modMonomialInProof i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [polynomialIdentity_41]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨w, hw, hwA⟩ := comapEqValuation ξ t A (Set.finite_range _) hinj S hS hspanImpl
  refine ⟨w, hw, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hwa⟩ := hwA a
  rw [hwa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine subalgebraMetric_3 hbal hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [modMonomialInProof i, derivationEqSum_6] at this

end Arithmetic.Hyperbolic.Log
