module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.SizedThetaPresentations.SubalgebraEqProdCexp
public import P.ThetaNullHeights.SizedThetaPresentations.ArithmeticAbelianHeightsCarrier
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Matrix Complex Arithmetic.V.EffectiveForm

variable {g : ℕ}

private theorem expIdentity_96 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def matrixInProof_470 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem matrixIdentity_418 (k m : Fin 4) : matrixInProof_215 k m = 1 / 2 - (matrixInProof_470 k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [matrixInProof_215, matrixInProof_470]

private theorem sumEqMatrix_3 {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (matrixInProof_470 k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (matrixInProof_470 k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem powEqSum_8 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CharZeroDerivationRankGermData g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * expInProof_39 (fun i j => (a i j : ℝ) / M) β *
            prodCexp_5 S τ (matrixInProof_269 (fun i j => (a i j : ℝ) / M) α)
              (matrixInProof_250 (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, prodCexp (S k) M τ (fun j => ∑ i, (matrixInProof_215 k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have hH0 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose mulBoundInProof hsa using ha'
  choose constantCoeffEqAdd hsbImpl using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = mulBoundInProof j - ∑ m, matrixInProof_470 k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = constantCoeffEqAdd j - ∑ m, matrixInProof_470 k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have hred : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : CharZeroDerivationRankGermData g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        prodCexp_2 s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * prodCexp s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := prodCexpEqExp hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using hred
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have hMc : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have coeffCondition_100 : (H : ℝ) ≠ 0 := by exact_mod_cast hH0
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH0
  have hshift : ∀ α, matrixInProof_269 (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := sumEqMatrix_3 k matrixInProof_215 matrixIdentity_418 coeffCondition_100 hMr (fun m => (a m j : ℝ)) (mulBoundInProof j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [matrixInProof_269]
    rw [h, ha']
    push_cast
    ring
  have hargImpl : ∀ (z : Fin 4 → Fin g → ℂ) β, matrixInProof_250 (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (matrixInProof_215 k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (matrixInProof_215 k m : ℂ) = 1 / 2 - (matrixInProof_470 k m : ℂ) := fun k m => by
      rw [matrixIdentity_418]
      push_cast
      ring
    have h := sumEqMatrix_3 k (fun k m => (matrixInProof_215 k m : ℂ)) ht hHc hMc (fun m => (b m j : ℂ)) (constantCoeffEqAdd j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast hsbImpl j)
    simp only [matrixInProof_250, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := expIdentity_96 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have hprodImpl : ∏ k, prodCexp_2 (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (matrixInProof_215 k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, prodCexp (S k) M τ (fun j => ∑ i, (matrixInProof_215 k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, hargImpl]
  simp only [prodCexp_5, expInProof_39]
  rw [hprodImpl, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem evenInProof_4 (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem evenInProof_6 {M : ℕ} {a b c d : CharZeroDerivationRankGermData g M} (h : EvenCondition a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → CharZeroDerivationRankGermData g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem evenInProof_3 {M : ℕ} {a b c d : CharZeroDerivationRankGermData g M} (h : EvenCondition a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → CharZeroDerivationRankGermData g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem prodCexpEqCard_2 {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    prodCexp_2 s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * prodCexp s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [prodCexp]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, prodCexpEqCard, prodCexp, Int.cast_neg, Int.cast_one]

private theorem prodCexpEqCard_3 {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → CharZeroDerivationRankGermData g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    prodCexp_5 S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * prodCexp (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => prodCexpEqCard_2 (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem existsExpMatrix_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → CharZeroDerivationRankGermData g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → CharZeroDerivationRankGermData g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, prodCexp 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, prodCexp 0 M τ (fun t => ∑ r, (matrixInProof_215 k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                prodCexp ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (matrixInProof_215 i k : ℂ) * (matrixInProof_215 i' k' : ℂ) *
                ∏ m, prodCexp ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (matrixInProof_215 m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := powEqSum_8 hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => evenInProof_4 ε _ hε (hχ₁ t))
    (fun t => evenInProof_4 ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := prodCexpEqCard_3 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, summableCexpEq hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← prodCexpEqCard_3 _ τ χ ε hε z, prodCexpSingle hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (matrixInProof_215 i k : ℂ) * (matrixInProof_215 i' k' : ℂ) * e

private theorem matrixEqMul_43 (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (matrixInProof_215 i k : ℂ) * (matrixInProof_215 i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, matrixInProof_215]
  ring


private theorem arithmeticAbelianHeightsEq_3 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem sumIdentity_258 {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def arithmeticAbelianHeights_179 (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem finCasesNegOnePowEqOrEq (e : Fin 2 × Fin 2) (i : Fin 4) : arithmeticAbelianHeights_179 e i = 1 ∨ arithmeticAbelianHeights_179 e i = -1 := by
  fin_cases i <;> simp [arithmeticAbelianHeights_179, neg_one_pow_eq_or]

private theorem multisetEqAdd_2 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((arithmeticAbelianHeights_179 e 0 * arithmeticAbelianHeights_179 e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((arithmeticAbelianHeights_179 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, arithmeticAbelianHeights_179,
    arithmeticAbelianHeightsEq_3, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem multisetEqAdd (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((arithmeticAbelianHeights_179 e 0 * arithmeticAbelianHeights_179 e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((arithmeticAbelianHeights_179 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← multisetEqAdd_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem matrixEqProdCexp {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : CharZeroDerivationRankGermData g M} (h : EvenCondition a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * prodCexp 0 M τ 0 (q p).1 *
          prodCexp 0 M τ 0 (q p).2.1 * prodCexp 0 M τ 0 (q p).2.2.1 * prodCexp 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d *
            (prodCexp {j} M τ 0 a * prodCexp {k} M τ 0 b + prodCexp {k} M τ 0 a * prodCexp {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * prodCexp 0 M τ 0 (q p).1 *
            prodCexp 0 M τ 0 (q p).2.1 * prodCexp 0 M τ 0 (q p).2.2.1 *
            prodCexp {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => existsExpMatrix_2 hM h2 ![a, b, c, d] (arithmeticAbelianHeights_179 e) (finCasesNegOnePowEqOrEq e)
    (evenInProof_6 h) (evenInProof_3 h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      arithmeticAbelianHeights_179 p.1 0 * arithmeticAbelianHeights_179 p.1 1 = 1 ∨ arithmeticAbelianHeights_179 p.1 0 * arithmeticAbelianHeights_179 p.1 1 = -1 := fun p => by
    rcases finCasesNegOnePowEqOrEq p.1 0 with h0 | h0 <;> rcases finCasesNegOnePowEqOrEq p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => arithmeticAbelianHeights_179 p.1 0 * arithmeticAbelianHeights_179 p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((arithmeticAbelianHeights_179 e 0 * arithmeticAbelianHeights_179 e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      arithmeticAbelianHeightsEq_3] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, arithmeticAbelianHeights_179]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((arithmeticAbelianHeights_179 e 0 * arithmeticAbelianHeights_179 e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sumIdentity_258 (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, matrixEqMul_43,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [multisetEqAdd (fun s m => prodCexp s M τ 0 (![a, b, c, d] m))] at key
    simp only [arithmeticAbelianHeightsEq_3] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem boundedDegree_90 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : Bounded s P) :
    Bounded t P :=
  (boundedDegree_2 σ σ s t P 0).1 h hP

private theorem boundedDegreeMvPolynomial_99 {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := boundedDegree_2 σ σ 0 0 0 0
  exact h i

private theorem boundedDegreeMvPolynomial_69 {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : Bounded 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := boundedDegree_2 σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem boundedDegree_77 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded s P) (hQ : Bounded t Q) :
    Bounded (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ s t P Q
  exact h hP hQ

private theorem boundedDegree_135 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded s P) (k : ℕ) :
    Bounded (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ s s P P
  exact h hP k

private theorem boundedDegreeMembership_10 {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, Bounded s (f i)) : Bounded (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ ι s s 0 0
  exact (h S f hf).1

private theorem evenCondition_3 {M : ℕ} (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M) :
    EvenCondition e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem expEqPow_8 {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = expInProof_7 M ^ (8 * M * (m % M)) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h8Impl : expInProof_7 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [expInProof_7, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, h8Impl]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem powLeAdd_36 {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.bLePow 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.bLePow 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.powBoundInProof_7 _)
  have hPowIdentity_164 : 8 * M ≤ G^[3] (g + M) := h.mulLeMax (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have hPowIdentity_746 : 8 * M * M ≤ G^[4] (g + M) := h.mulLeMax hPowIdentity_164 (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.powLeExp hg1
  have hAckIdentity_2 : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.mulLeMax h2g h2g
  have expInProof_148 : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.mulLeMax (h.up (hk 4 (by norm_num)) (by norm_num)) hAckIdentity_2
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.add_memInProof hPowIdentity_746 (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.add_memInProof hA (h.up expInProof_148 (by norm_num))) (by norm_num)

private theorem aevalEqExp_3 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : CharZeroDerivationRankGermData g M) :
    aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * prodCexp 0 M τ 0 x * prodCexp 0 M τ 0 y *
        prodCexp 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    expInProof, tsumCongrMultisetEq, expEqPow_8 hM]

private theorem univEqSum_4 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem evenCarrierEvenCondition : LiftSizedConditionCondition_3 := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M) =>
    matrixEqProdCexp hM h2 (evenCondition_3 a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have htermImpl : ∀ p, Bounded (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ) := fun p => by
      have hC : Bounded 0 (C (u a e e' p) : MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ) :=
        boundedDegreeMvPolynomial_69 (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine boundedDegree_90 ?_ (boundedDegree_77 (boundedDegree_77 (boundedDegree_77 (boundedDegree_77 hC
        (boundedDegree_135 (boundedDegreeMvPolynomial_99 none) _)) (boundedDegreeMvPolynomial_99 _)) (boundedDegreeMvPolynomial_99 _)) (boundedDegreeMvPolynomial_99 _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact boundedDegree_90 ((Nat.add_le_add_left hcard _).trans (powLeAdd_36 hG g M))
      (boundedDegreeMembership_10 _ _ fun p _ => htermImpl p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, expInProof M τ c = prodCexp 0 M τ 0 c := fun c => tsumCongrMultisetEq M τ 0 c
    have hvImpl : ∀ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * prodCexp 0 M τ 0 (q a e e' p).1 *
            prodCexp 0 M τ 0 (q a e e' p).2.1 * prodCexp 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => aevalEqExp_3 hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [hvImpl, hθ]
      rw [univEqSum_4 (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [hvImpl, hθ, prodCexp_4]
      rw [univEqSum_4 (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end Arithmetic.AbelianHeights.ThetaNullHeight
