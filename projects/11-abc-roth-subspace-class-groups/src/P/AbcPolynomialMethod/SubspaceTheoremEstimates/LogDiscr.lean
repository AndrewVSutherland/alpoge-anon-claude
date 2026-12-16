import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldMatrixCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LogIdentityLeSelfPow
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem totalDegreeTotalDegreeFinsetSumLe (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvPolynomialInProof_111 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomialLeOne_2 _)

theorem totalDegreeTotalDegreeMul (j : Fin N) :
    (mvPolynomialInProof_134 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (InrCarrierCarrier N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolynomialEqZero_10, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolynomialLeOne_2 _
    _ = N - 1 := by simp

theorem mvPolynomialLeCard_6 {G : InrCarrier_2 N q r₁ → ℕ} {subalgebraInProof_8 : ℕ} (hG : ∀ g, G g ≤ subalgebraInProof_8)
    (s : Finset (InrCarrier_2 N q r₁)) :
    (∏ g ∈ s, (X (InrCarrierCarrier.u g) : MvPolynomial (InrCarrierCarrier N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (InrCarrier_2 N q r₁) * subalgebraInProof_8 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (mvPolynomialLeOne_2 _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : InrCarrier_2 N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : InrCarrier_2 N q r₁, subalgebraInProof_8 := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (InrCarrier_2 N q r₁) * subalgebraInProof_8 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem subgroupLeCard (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : InrCarrier_2 N q r₁ → ℕ) (subgroupInProof_8 subalgebraInProof_8 : ℕ) (hG : ∀ g, G g ≤ subalgebraInProof_8)
    (x : InrCarrierCarrier_2 N q d r₁) :
    (mvPolynomialInProof_65 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ e G subgroupInProof_8 x).totalDegree ≤
      Fintype.card (InrCarrier_2 N q r₁) * subalgebraInProof_8 + e + r₁ + N + 3 := by
  have hX : ∀ l : InrCarrierCarrier N q d r₁, (X l : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree ≤ 1 :=
    mvPolynomialLeOne_2
  have ecInProof_2 : ∀ l l' : InrCarrierCarrier N q d r₁, (X l * X l' : MvPolynomial (InrCarrierCarrier N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have hAddIdentity_11 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (mvPolynomialInProof_134 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    totalDegreeTotalDegreeMul
  have hP := mvPolynomialLeCard_6 (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (InrCarrierCarrier.epImpl ρ); have := totalDegreeTotalDegreeFinsetSumLe (d := d) (r₁ := r₁) B (finiteIndexInProof_15 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((ecInProof_2 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX InrCarrierCarrier.polynomialMvPolynomial
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX InrCarrierCarrier.maxLeRange
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hAddIdentity_11 (M : R) r₁
      have := totalDegreeTotalDegreeFinsetSumLe (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (InrCarrierCarrier.u g) : MvPolynomial (InrCarrierCarrier N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (InrCarrierCarrier.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hAddIdentity_11]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (InrCarrierCarrier.A g)
      have hw : (mvPolynomialInProof_131 (d := d) R G g).totalDegree ≤ Fintype.card (InrCarrier_2 N q r₁) * subalgebraInProof_8 := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ecInProof_2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ecInProof_2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((ecInProof_2 _ _).trans (by omega)) ((ecInProof_2 _ _).trans (by
          omega)))

end

theorem unfoldSumLeSumLe (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold arithmeticRoth_7 kappa15
  calc kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8 N q ≤ kappa9 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = kappa9 N q t * N * kappa5 N t := by rw [mul_assoc]

theorem monotoneInProof_41 (N q d t u : ℕ) : Monotone (kappa18 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [kappa18]
  · show kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
    omega

theorem powIdentity_247 (N q d t u : ℕ) : ∃ S : ℕ, kappa22 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    kappa10 N q t ≤ S ∧ kappa5 N t ≤ S ∧ kappa12 N q d t ≤ S ∧ kappa13 N q d t ≤ S ∧ kappa15 N q t ≤ S ∧
    kappa20 N q t ≤ S ∧ kappa19 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem cardCondition_7 : CardCondition_23 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := powIdentity_247 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hPowEqMulLeMul_3 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hPowEqMulLeMul_5 : kappa20 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (InrCarrier_2 N q (kappa5 N t)) = kappa20 N q t := by
    simp [InrCarrier_2, kappa20]
  have hL : Fintype.card (InrCarrierCarrier N q d (kappa5 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      kappa20 N q t + kappa20 N q t * (N * (N - 1)) + kappa20 N q t + 8 := by
    simp only [InrCarrierCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (InrCarrierCarrier_2 N q d (kappa5 N t)) = d * (N * (N - 1)) + d + 2 +
      kappa20 N q t * (N * (N - 1)) + 4 := by
    simp only [InrCarrierCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨xLePow_12 hS ?_, xLePow_12 hS ?_, xLePow_12 hS (by omega),
    xLePow_12 hS (by omega), fun j hj => xLePow_12 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [arithmeticRoth_6]; omega
    · have hj' : kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u d := monotoneInProof_41 N q d t u (by omega)
      have : arithmeticRoth_6 N q d t u (j + 1) ≤ kappa19 N q d t u (d + 1) := by
        simp only [arithmeticRoth_6, kappa19, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x
    refine (subgroupLeCard B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ _ _ _ _ (unfoldSumLeSumLe N q t) x).trans
      (xLePow_12 hS ?_)
    have hIndepGt : kappa20 N q t * kappa15 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem logDiscr_10 : NumberFieldMatrixCondition_10 := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold logDiscr_3
  linarith

end ExplicitBounds.SubspaceTheorem
