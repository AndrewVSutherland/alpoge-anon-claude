import P.AbcPolynomialMethod.SubspaceTheoremEstimates.CardMatrixCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LogIdentityLeSelfPow

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem mvPolynomialInProof_820 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvPolynomialInProof_107 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomialLeOne_2 _)

theorem mvPolynomialInProof_896 (j : Fin N) :
    (mvPolynomialInProof_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (InrCarrier N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolynomialEqZero_10, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolynomialLeOne_2 _
    _ = N - 1 := by simp

theorem prodMemMvPolynomial_3 (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, mvPolynomialInProof_257 (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (mvPolynomialInProof_257 (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (mvPolynomialLeOne_2 _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem mvPolynomialLeAdd_24 (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (e G subgroupInProof_8 r : ℕ) (x : InrCarrierCarrier_3 N q d) :
    (mvPolynomialInProof_155 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ e G subgroupInProof_8 r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : InrCarrier N q d, (X l : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ 1 :=
    mvPolynomialLeOne_2
  have ecInProof_2 : ∀ l l' : InrCarrier N q d, (X l * X l' : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (InrCarrier N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hAddIdentity_11 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (InrCarrier N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (mvPolynomialInProof_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    mvPolynomialInProof_896
  have hP := prodMemMvPolynomial_3 (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (InrCarrier.epImpl ρ); have := mvPolynomialInProof_820 (d := d) B (finiteIndexInProof_15 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((ecInProof_2 _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (InrCarrier.epImpl ρ) : MvPolynomial (InrCarrier N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (InrCarrier.epImpl ρ) : MvPolynomial (InrCarrier N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX InrCarrier.polynomialMvPolynomial
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX InrCarrier.maxLeRange
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hAddIdentity_11 (M : R) r
      have := mvPolynomialInProof_820 (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (InrCarrier.u g i) : MvPolynomial (InrCarrier N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (InrCarrier.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hAddIdentity_11]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (InrCarrier.A g)
      have hw : (mvPolynomialInProof_254 (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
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
      exact (totalDegree_add _ _).trans (max_le ((ecInProof_2 _ _).trans (by omega))
          ((ecInProof_2 _ _).trans (by omega)))

end

theorem monotoneInProof_51 (N q d t u : ℕ) : Monotone (explicitBounds_30 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [explicitBounds_30]
  · show explicitBounds_30 N q d t u (j + 1) ≤ explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t +
      (d - 1) * (4 * (explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t) + 2 + explicitBounds_42 N q d t u)
    omega

theorem explicitBoundsIdentity_21 (N q d t u : ℕ) : ∃ S : ℕ, primeWittVector N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    explicitBounds_10 N q t ≤ S ∧ matrixZModEqProd N q t ≤ S ∧ explicitBounds_8 N q d t ≤ S ∧ eD N q d t ≤ S ∧ explicitBounds_21 N q t ≤ S ∧
    explicitBounds_22 N q t ≤ S ∧ explicitBounds_31 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem leSelfPowMulLeMulLeft : CardMatrixCondition_4 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := explicitBoundsIdentity_21 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hPowEqMulLeMul_3 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have hPowEqMulLeMul_5 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (InrCarrier N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      explicitBounds_22 N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [InrCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, explicitBounds_22]
    ring
  have hR : Fintype.card (InrCarrierCarrier_3 N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [InrCarrierCarrier_3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨xLePow_12 hS ?_, xLePow_12 hS ?_, xLePow_12 hS (by omega),
    xLePow_12 hS (by omega), fun j hj => xLePow_12 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [explicitBounds_18]; omega
    · have hj' : explicitBounds_30 N q d t u (j + 1) ≤ explicitBounds_30 N q d t u d := monotoneInProof_51 N q d t u (by omega)
      have : explicitBounds_18 N q d t u (j + 1) ≤ explicitBounds_31 N q d t u (d + 1) := by
        simp only [explicitBounds_18, explicitBounds_31, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x
    refine (mvPolynomialLeAdd_24 B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ _ _ _ _ x).trans
      (xLePow_12 hS ?_)
    have hIndepGt : q * N * explicitBounds_11 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((mulLeMulRightSubLeLe q t (by omega)).trans hG)).trans h2
    omega

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
