import P.AbcPolynomialMethod.NumberFieldAbcTriples.CardMatrixCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open MvPolynomial

theorem mvPolynomialLeOne_2 {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem mvPolynomialEqZero_10 {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem mvPolynomialInProof_673 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvPolynomialInProof_107 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomialLeOne_2 _)

theorem mvPolynomialInProof_594 (j : Fin N) : (mvPolynomialInProof_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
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

theorem mvPolynomialInProof_636 (f : Fin q) :
    (mvPolynomialInProof_57 (d := d) R f : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => mvPolynomialLeOne_2 _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem mvPolynomialLeAdd_10 (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : InrCarrierCarrier_3 N q d) :
    (mvPolynomialInProof_194 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : InrCarrier N q d, (X l : MvPolynomial (InrCarrier N q d)
      R).totalDegree ≤ 1 := mvPolynomialLeOne_2
  have ecInProof_2 : ∀ l l' : InrCarrier N q d, (X l * X l' : MvPolynomial (InrCarrier N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (InrCarrier N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (mvPolynomialInProof_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 := mvPolynomialInProof_594
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (InrCarrier.epImpl ρ); have := mvPolynomialInProof_673 (d := d) B (finiteIndexInProof_15 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((ecInProof_2 _ _).trans (by
      omega)))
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
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (InrCarrier.u f i) : MvPolynomial (InrCarrier N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX InrCarrier.maxLeRange
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (InrCarrier N q d) R) r
      rw [hC, mul_zero] at hp
      have := mvPolynomialInProof_673 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (InrCarrier.u f i) : MvPolynomial (InrCarrier N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (InrCarrier.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (InrCarrier.A f); have := mvPolynomialInProof_636 (R := R) (N := N) (d := d) f; omega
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

theorem monotoneLog (N q d t u : ℕ) : Monotone (logInProof_71 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [logInProof_71]
  · show logInProof_71 N q d t u (j + 1) ≤ logInProof_71 N q d t u (j + 1) + logInProof_53 N q d t +
      (d - 1) * (4 * (logInProof_71 N q d t u (j + 1) + logInProof_53 N q d t) + 2 + logInProof_70 N q d t u)
    omega

theorem logIdentity_89 (N q d t u : ℕ) : ∃ S : ℕ, traceEqMul N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    logInProof_21 N q t ≤ S ∧ mvPolynomialSupport N q t ≤ S ∧ logInProof_18 N q d t ≤ S ∧ logInProof_5 N q d t ≤ S ∧ toFunInvFun_3 N q t ≤ S ∧
    logInProof_75 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem xLePow_12 {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem logIdentityLeSelfPow : CardMatrixCondition_3 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := logIdentity_89 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNatDegreeBound : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hPowEqMulLeMul_3 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hPowEqMulLeMul_8 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨xLePow_12 hS ?_, xLePow_12 hS ?_, xLePow_12 hS (by omega),
    xLePow_12 hS (by omega), fun j hj => xLePow_12 hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [logInProof_49]; omega
    · have hj' : logInProof_71 N q d t u (j + 1) ≤ logInProof_71 N q d t u d := monotoneLog N q d t u (by omega)
      have : logInProof_49 N q d t u (j + 1) ≤ logInProof_75 N q d t u (d + 1) := by
        simp only [logInProof_49, logInProof_75, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x
    refine (mvPolynomialLeAdd_10 B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ _ _ _ x).trans (xLePow_12 hS ?_)
    have hPowIdentity_246 : q * N * toFunInvFun_3 N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end ExplicitBounds.SubspaceTheorem
