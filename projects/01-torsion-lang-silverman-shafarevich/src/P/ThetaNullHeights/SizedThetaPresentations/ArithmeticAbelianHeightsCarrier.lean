module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivEqVolume

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open Matrix Complex Arithmetic.AbelianHeights Arithmetic.MatrixConditionSubmonoidSingleData

variable {g : ℕ}

abbrev ArithmeticAbelianHeightsCarrier_5 (g M : ℕ) : Type :=
  CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M

abbrev ArithmeticAbelianHeightsCarrier_4 (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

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

private theorem multisetEqSum_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → CharZeroDerivationRankGermData g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CharZeroDerivationRankGermData g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (matrixInProof_215 k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, prodCexp 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, prodCexp 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, prodCexp ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (matrixInProof_215 i k : ℂ) *
              ∏ m, prodCexp ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have logHeightLeFinrank : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := powEqSum_8 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => logHeightLeFinrank _ (he j).1) (fun j => logHeightLeFinrank _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, prodCexp (S i) M τ (z i) (e i) = prodCexp_5 S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [prodCexp_5, prodCexp, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, prodCexp 0 M τ (z i) (e i) = prodCexp_5 0 τ _ _ from hP 0 τ z, summableCexpEq hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, prodCexpSingle_2 hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (matrixInProof_215 i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem cardIdentity_128 {M : ℕ} (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) :
    ∃ (c' : CharZeroDerivationRankGermData g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        prodCexp S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * prodCexp S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := prodCexpEqExp hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← prodCexpEqCard]
  unfold prodCexp
  congr 1 <;> funext j <;> simp <;> ring

private theorem powEqExp_3 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ (q : ArithmeticAbelianHeightsCarrier_4 g → ArithmeticAbelianHeightsCarrier_5 g M) (n : ArithmeticAbelianHeightsCarrier_4 g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d *
            (prodCexp 0 M τ z b * prodCexp {j} M τ z a - prodCexp 0 M τ z a * prodCexp {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * prodCexp 0 M τ z (q p).1 * prodCexp 0 M τ z (q p).2.1 *
            prodCexp 0 M τ 0 (q p).2.2.1 * prodCexp {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := multisetEqSum_2 hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixInProof_215 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixInProof_215, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : ArithmeticAbelianHeightsCarrier_5 g M → ℂ,
      ∀ x, F x = prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 * prodCexp 0 M τ 0 x.2.2.1 *
        prodCexp {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, prodCexp ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, prodCexp ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, matrixInProof_215, hF]
        ring
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem algebraMapIdentity_289 (F : subalgebraOpens g) :
    subalgebraOpens_7 g F = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g F) := rfl

private theorem algebraMapIdentity_211 (M : ℕ) (j : Fin g) (a : CharZeroDerivationRankGermData g M) :
    derivationInProof_9 j (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_2 M a)) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 a) := by
  rw [algebraMapIdentity_59, subalgebraOpens_2, Derivation.leibniz,
    subalgebraOpensEqZero, subalgebraOpensIdentity, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem fIdentity_32 {f f' : subalgebraOpens_11 g} (h : ∀ x, subalgebraInProof_12.valueImpl x f = subalgebraInProof_12.valueImpl x f') :
    f = f' := Subtype.ext (funext h)

private theorem valueEqInl_3 (x : opensInProof_3 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : CharZeroDerivationRankGermData g M) : subalgebraInProof_12.valueImpl x (subalgebraOpens_20 s M r c) =
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem valueEqInr (x : opensInProof_3 g) : subalgebraInProof_12.valueImpl x (subalgebraOpens_21 g) = x.1 (.inr none) := rfl

private theorem valueEqInl_2 (x : opensInProof_3 g) :
    subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (subalgebraOpens_8 g)) = x.1 (.inl none) := rfl

private theorem valueEqInl (x : opensInProof_3 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CharZeroDerivationRankGermData g M) : subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (subalgebraOpens_9 s M c)) =
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) 0 c := rfl

theorem expEqAlgebraMap_2 {ι : Type} [Fintype ι] {M : ℕ} {a b c d : CharZeroDerivationRankGermData g M} (q : ι → ArithmeticAbelianHeightsCarrier_5 g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d *
          (prodCexp 0 M τ z b * prodCexp {j} M τ z a - prodCexp 0 M τ z a * prodCexp {j} M τ z b) =
        ∑ x : ι, l x * prodCexp 0 M τ z (q x).1 * prodCexp 0 M τ z (q x).2.1 *
          prodCexp 0 M τ 0 (q x).2.2.1 * prodCexp {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
        (algebraMapSubalgebraOpens M b * derivationInProof_9 j (algebraMapSubalgebraOpens M a) -
          algebraMapSubalgebraOpens M a * derivationInProof_9 j (algebraMapSubalgebraOpens M b)) =
      ∑ x : ι, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * algebraMapSubalgebraOpens M (q x).1 * algebraMapSubalgebraOpens M (q x).2.1 *
        subalgebraOpens_7 g (expInProof_5 M (q x).2.2.1) * subalgebraOpens_13 M (q x).2.2.2 j := by
  have hA :
      (2 : subalgebraOpens_11 g) ^ g * subalgebraOpens_12 g (expInProof_5 M c) * subalgebraOpens_12 g (expInProof_5 M d) *
          (subalgebraOpens_2 M b * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 a) -
            subalgebraOpens_2 M a * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (subalgebraOpens_11 g) (l x) * subalgebraOpens_2 M (q x).1 * subalgebraOpens_2 M (q x).2.1 *
          subalgebraOpens_12 g (expInProof_5 M (q x).2.2.1) * subalgebraOpens_12 g (subalgebraOpens_8 g * subalgebraOpens_9 {j} M (q x).2.2.2) := by
    refine fIdentity_32 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      subalgebraOpens_2, expInProof_5, valueEqInl_3, valueEqInr, valueEqInl_2,
      valueEqInl, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)] at h
  simp only [algebraMapSubalgebraOpens, algebraMapIdentity_211, subalgebraOpens_13, algebraMapIdentity_289, map_mul]
  linear_combination h

theorem expEqAlgebraMap {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ (q : ArithmeticAbelianHeightsCarrier_4 g → ArithmeticAbelianHeightsCarrier_5 g M) (n : ArithmeticAbelianHeightsCarrier_4 g → ℕ), ∀ j : Fin g,
      (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
          (algebraMapSubalgebraOpens M b * derivationInProof_9 j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * derivationInProof_9 j (algebraMapSubalgebraOpens M b)) =
        ∑ p, algebraMap ℂ (SubalgebraOpensCarrier g) (exp (2 * Real.pi * I / M) ^ n p) * algebraMapSubalgebraOpens M (q p).1 *
          algebraMapSubalgebraOpens M (q p).2.1 * subalgebraOpens_7 g (expInProof_5 M (q p).2.2.1) * subalgebraOpens_13 M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := powEqExp_3 hM h2 h
  exact ⟨q, n, expEqAlgebraMap_2 q _ hrel⟩

theorem matrixEqMul_48 {M : ℕ} (c : ℕ) (E : Fin g → CharZeroDerivationRankGermData g M) :
    subalgebraOpens_14 g c * (Matrix.of fun i j => subalgebraOpens_13 M (E i) j).det = c * subalgebraOpens_7 g (subalgebraOpens_4 M E) := by
  symm
  have hm : (Matrix.of fun i j => subalgebraOpens_13 M (E i) j) =
      (subalgebraOpens_7 g).mapMatrix (subalgebraOpens_8 g • Matrix.of fun i j => subalgebraOpens_9 {j} M (E i)) := by
    ext i j
    rfl
  rw [subalgebraOpens_14, subalgebraOpens_4, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end Arithmetic.AbelianHeights.SizedThetaPresentations
