module
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma expIdentity_202 (n m : Fin g → ℤ) (a : Fin g → ℝ) :
    exp (2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ fun j => (m j : ℂ))) =
      exp (2 * Real.pi * I * ∑ j, (a j : ℂ) * m j) := by
  have h : 2 * (Real.pi : ℂ) * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ fun j => (m j : ℂ)) =
      2 * Real.pi * I * ∑ j, (a j : ℂ) * m j + ((∑ j, n j * m j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cexpEqExp_28 (τ : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) (u : Fin g → ℝ) :
    cexpInProof τ (fun j => z j + w j) u =
      exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ w)) * cexpInProof τ z u := by
  unfold cexpInProof
  rw [← Complex.exp_add]
  congr 1
  have h : (fun j => z j + w j) = z + w := rfl
  rw [h, dotProduct_add]
  ring

private lemma cexpIdentity_25 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    cexpInProof τ (-z) (-u) = cexpInProof τ z u := by
  unfold cexpInProof
  have h : (fun j => (((-u) j : ℝ) : ℂ)) = -fun j => (u j : ℂ) := by
    funext j
    simp
  rw [h]
  simp [Matrix.mulVec_neg]

private lemma prodEqCard_4 (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    prodInProof s (-u) = (-1) ^ s.card * prodInProof s u := by
  unfold prodInProof
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    ring

private def existsPresheafStalk {M : ℕ} (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < M)
    generalize x % (M : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma toNatOfNonnegEmodNonnegEq_3 {M : ℕ} (hM : 0 < M) (x : ℤ) : ((existsPresheafStalk hM x : ℕ) : ℤ) = x % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem prodCexpIdentity (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (m : Fin g → ℤ) (z : Fin g → ℂ) : prodCexp_2 s τ (fun j => a j + m j) z = prodCexp_2 s τ a z := by
  unfold prodCexp_2
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 2 <;> funext j <;> simp <;> ring

theorem prodCexpEqExp_2 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    prodCexp_2 s τ a (fun j => z j + m j) =
      exp (2 * Real.pi * I * ∑ j, (a j : ℂ) * m j) * prodCexp_2 s τ a z := by
  unfold prodCexp_2
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [cexpEqExp_28 τ z (fun j => (m j : ℂ)), expIdentity_202]
  ring

theorem prodCexpEqCard (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : prodCexp_2 s τ (-a) (-z) = (-1) ^ s.card * prodCexp_2 s τ a z := by
  unfold prodCexp_2
  rw [← tsum_mul_left]
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, ← prodEqCard_4, ← cexpIdentity_25 τ z]
  congr 2 <;> funext j <;> simp <;> ring

theorem prodCexpEqExp {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    ∃ (c : CharZeroDerivationRankGermData g M) (k : ℕ), (∀ j, ((c.1 j : ℕ) : ℤ) ≡ a j [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ b j [ZMOD M]) ∧
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        prodCexp_2 s τ (fun j => (a j : ℝ) / M) (fun j => z j + (b j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ k * prodCexp s M τ z c := by
  set N : ℤ := ∑ j, a j % M * (b j / M) with hN
  refine ⟨(fun j => existsPresheafStalk hM (a j), fun j => existsPresheafStalk hM (b j)), (N % M).toNat,
    fun j => ⟨?_, ?_⟩, fun s τ z => ?_⟩
  · rw [toNatOfNonnegEmodNonnegEq_3]
    exact Int.mod_modEq _ _
  · rw [toNatOfNonnegEmodNonnegEq_3]
    exact Int.mod_modEq _ _
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hres : ∀ x : ℤ, ((existsPresheafStalk hM x : ℕ) : ℂ) = ((x % M : ℤ) : ℂ) := fun x => by
    rw [← toNatOfNonnegEmodNonnegEq_3 hM x]
    simp
  have hA : (fun j => (a j : ℝ) / M) = fun j => ((existsPresheafStalk hM (a j) : ℕ) : ℝ) / M + ((a j / M : ℤ) : ℝ) := by
    funext j
    have h1 : ((existsPresheafStalk hM (a j) : ℕ) : ℝ) = ((a j % M : ℤ) : ℝ) := by
      rw [← toNatOfNonnegEmodNonnegEq_3 hM (a j)]
      simp
    have h2 : ((a j : ℤ) : ℝ) = ((a j % M : ℤ) : ℝ) + M * ((a j / M : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (a j) M).symm
    rw [h1]
    conv_lhs => rw [h2]
    field_simp
  have hB : (fun j => z j + (b j : ℂ) / M) =
      fun j => (z j + ((existsPresheafStalk hM (b j) : ℕ) : ℂ) / M) + ((b j / M : ℤ) : ℂ) := by
    funext j
    have h2 : ((b j : ℤ) : ℂ) = ((b j % M : ℤ) : ℂ) + M * ((b j / M : ℤ) : ℂ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (b j) M).symm
    rw [hres, h2]
    field_simp
    ring
  have hk : (((N % M).toNat : ℕ) : ℤ) = N % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hNBound_5 : ((N : ℤ) : ℂ) = (((N % M).toNat : ℕ) : ℂ) + M * ((N / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv N M
    rw [← hk] at h
    exact_mod_cast h.symm
  have hS : ∑ j, ((((existsPresheafStalk hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ) = (N : ℂ) / M := by
    rw [hN]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hres]
    field_simp
  have hexpImpl : exp (2 * Real.pi * I * ∑ j, ((((existsPresheafStalk hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ)) =
      exp (2 * Real.pi * I / M) ^ (N % M).toNat := by
    have h : 2 * (Real.pi : ℂ) * I * ∑ j, ((((existsPresheafStalk hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ) =
        ((N % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((N / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hS, hNBound_5]
      field_simp
    rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc prodCexp_2 s τ (fun j => (a j : ℝ) / M) (fun j => z j + (b j : ℂ) / M)
      = prodCexp_2 s τ (fun j => ((existsPresheafStalk hM (a j) : ℕ) : ℝ) / M)
          (fun j => (z j + ((existsPresheafStalk hM (b j) : ℕ) : ℂ) / M) + ((b j / M : ℤ) : ℂ)) := by
        rw [hA, hB]
        exact prodCexpIdentity _ _ _ (fun j => a j / M) _
    _ = _ := prodCexpEqExp_2 _ _ _ _ _
    _ = _ := by
        rw [hexpImpl]
        rfl

end Arithmetic.AbelianHeights
