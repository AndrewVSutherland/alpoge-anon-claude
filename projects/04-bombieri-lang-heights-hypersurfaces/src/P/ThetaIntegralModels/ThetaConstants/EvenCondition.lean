module
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpSingle
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpEqExp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def subalgebraInProof_60 (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def EvenCondition {M : ℕ} (a b c d : CharZeroDerivationRankGermData g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem expMemSubalgebra_3 (M : ℕ) : exp (2 * Real.pi * I / M) ∈ subalgebraInProof_60 M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem expMemSubalgebra (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ subalgebraInProof_60 M :=
  pow_mem (expMemSubalgebra_3 M) n

private theorem expMemSubalgebra_2 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ subalgebraInProof_60 M := by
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
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact expMemSubalgebra M _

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

theorem powEqSum_6 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CharZeroDerivationRankGermData g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ subalgebraInProof_60 M) ∧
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
  · refine mul_mem ?_ (prod_mem fun k _ => expMemSubalgebra M _)
    convert expMemSubalgebra_2 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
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

private theorem sumIdentity_595 {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ subalgebraInProof_60 M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ subalgebraInProof_60 M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem multisetEqSum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → CharZeroDerivationRankGermData g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CharZeroDerivationRankGermData g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ subalgebraInProof_60 M) ∧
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
  obtain ⟨q, l, hl, h⟩ := powEqSum_6 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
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

theorem powEqSum_5 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ l : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
      (∀ x, l x ∈ subalgebraInProof_60 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d *
            (prodCexp 0 M τ z b * prodCexp {j} M τ z a - prodCexp 0 M τ z a * prodCexp {j} M τ z b) =
          ∑ x, l x * prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 * prodCexp 0 M τ 0 x.2.2.1 *
            prodCexp {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := multisetEqSum hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, hSumIdentity_95⟩ := sumIdentity_595 l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, hSumIdentity_93⟩ := sumIdentity_595 l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixInProof_215 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixInProof_215, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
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
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hSumIdentity_95 F + hSumIdentity_93 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem powEqSum_9 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition e b c d) :
    ∃ l : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
      (∀ x, l x ∈ subalgebraInProof_60 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * prodCexp {j} M τ 0 e * prodCexp 0 M τ ((2 : ℂ) • z) b *
            prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d =
          ∑ x, l x * prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 *
            (prodCexp 0 M τ z x.2.2.2 * prodCexp {j} M τ z x.2.2.1 -
              prodCexp 0 M τ z x.2.2.1 * prodCexp {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := multisetEqSum hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose notBallCountable nn hneg using fun x : CharZeroDerivationRankGermData g M => cardIdentity_128 hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      subalgebraInProof_60 M := fun α β => mul_mem (hl α β)
    (mul_mem (expMemSubalgebra M _) (expMemSubalgebra M _))
  obtain ⟨L₁, hL₁, hSumIdentity_95⟩ := sumIdentity_595 _ (fun α β => (q α β 1, notBallCountable (q α β 3), q α β 0, notBallCountable (q α β 2))) hm
  obtain ⟨L₂, hL₂, hSumIdentity_93⟩ := sumIdentity_595 _ (fun α β => (q α β 0, notBallCountable (q α β 2), q α β 1, notBallCountable (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixInProof_215 k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixInProof_215, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
      ∀ x, F x = prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 *
        (prodCexp 0 M τ z x.2.2.2 * prodCexp {j} M τ z x.2.2.1 -
          prodCexp 0 M τ z x.2.2.1 * prodCexp {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, prodCexp ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, notBallCountable (q α β 3), q α β 0, notBallCountable (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, notBallCountable (q α β 2), q α β 1, notBallCountable (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, matrixInProof_215, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hSumIdentity_95 F + hSumIdentity_93 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem powEqSum_4 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : CharZeroDerivationRankGermData g M) :
    ∃ l : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
      (∀ x, l x ∈ subalgebraInProof_60 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * prodCexp 0 M τ z c ^ 4 =
          ∑ x, l x * prodCexp 0 M τ ((2 : ℂ) • z) x.1 * prodCexp 0 M τ 0 x.2.1 *
            prodCexp 0 M τ 0 x.2.2.1 * prodCexp 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := multisetEqSum hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, hLF⟩ := sumIdentity_595 l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixInProof_215 k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixInProof_215, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → ℂ,
      ∀ x, F x = prodCexp 0 M τ ((2 : ℂ) • z) x.1 * prodCexp 0 M τ 0 x.2.1 *
        prodCexp 0 M τ 0 x.2.2.1 * prodCexp 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, prodCexp 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → CharZeroDerivationRankGermData g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := hLF F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end Arithmetic.AbelianHeights
