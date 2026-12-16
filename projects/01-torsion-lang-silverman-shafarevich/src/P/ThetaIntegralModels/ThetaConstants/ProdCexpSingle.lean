module
public import P.ThetaIntegralModels.ThetaConstants.SummableCexpEq
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem prodCexpIdentity_8 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    prodCexp_5 (S + Pi.single k {l}) τ a z =
      prodCexp_2 (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, prodCexp_2 (S i) τ (a i) (z i) := by
  rw [prodCexp_5, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem hasDerivAtGtProdCexp (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => prodCexp_5 S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * prodCexp_5 (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => prodCexp_2 (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => hasDerivAtGtSum (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => prodCexp_5 S τ a (z + t • V)) h ?_
  simp only [prodCexpIdentity_8, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem hasDerivAtGtProdCexp_2 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => prodCexp_5 S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * prodCexp_5 (S + Pi.single k {j}) τ a z) 0 := by
  refine (hasDerivAtGtProdCexp S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem matrixIdentity_1203 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    matrixInProof_250 (z + t • fun k => c k • Pi.single j 1) β =
      matrixInProof_250 z β + t • fun k => (∑ m, (matrixInProof_215 k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (matrixInProof_215 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (matrixInProof_215 k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (matrixInProof_215 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (matrixInProof_215 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (matrixInProof_215 k m : ℂ) * z m l +
        t * ((∑ m, (matrixInProof_215 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem matrixIdentity_1287 (i k : Fin 4) : matrixInProof_215 k i = matrixInProof_215 i k := by
  fin_cases i <;> fin_cases k <;> simp [matrixInProof_215]

private theorem mulIdentity_1438 (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem matrixIdentity_1142 (i k : Fin 4) :
    ∑ m, (matrixInProof_215 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = matrixInProof_215 i k := by
  simp_rw [mul_comm (matrixInProof_215 k _ : ℂ)]
  rw [mulIdentity_1438, matrixIdentity_1287]

theorem prodCexpSingle_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    prodCexp_5 (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      expInProof_39 a β * ∑ k, (matrixInProof_215 i k : ℂ) *
        prodCexp_5 (Pi.single k {j}) τ (matrixInProof_269 a α) (matrixInProof_250 z β) := by
  have hL := hasDerivAtGtProdCexp_2 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β *
      prodCexp_5 0 τ (matrixInProof_269 a α) (matrixInProof_250 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (matrixInProof_215 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          prodCexp_5 (0 + Pi.single k {j}) τ (matrixInProof_269 a α) (matrixInProof_250 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [matrixIdentity_1203]
    exact hasDerivAtGtProdCexp_2 0 hτ _ _ _ j
  have e : (fun t : ℂ => prodCexp_5 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β *
        prodCexp_5 0 τ (matrixInProof_269 a α) (matrixInProof_250 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => summableCexpEq hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [mulIdentity_1438, matrixIdentity_1142, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem prodCexpSingle {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    prodCexp_5 (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      expInProof_39 a β * ∑ k, ∑ k', (matrixInProof_215 i k : ℂ) * (matrixInProof_215 i' k' : ℂ) *
        prodCexp_5 (Pi.single k {j} + Pi.single k' {j'}) τ (matrixInProof_269 a α) (matrixInProof_250 z β) := by
  have hL := hasDerivAtGtProdCexp_2 (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β *
      ∑ k, (matrixInProof_215 i k : ℂ) * prodCexp_5 (Pi.single k {j}) τ (matrixInProof_269 a α)
        (matrixInProof_250 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β * ∑ k, (matrixInProof_215 i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (matrixInProof_215 k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          prodCexp_5 (Pi.single k {j} + Pi.single k' {j'}) τ (matrixInProof_269 a α) (matrixInProof_250 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [matrixIdentity_1203]
    exact hasDerivAtGtProdCexp_2 _ hτ _ _ _ j'
  have e : (fun t : ℂ => prodCexp_5 (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, expInProof_39 a β *
        ∑ k, (matrixInProof_215 i k : ℂ) * prodCexp_5 (Pi.single k {j}) τ (matrixInProof_269 a α)
          (matrixInProof_250 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => prodCexpSingle_2 hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [mulIdentity_1438, matrixIdentity_1142] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic.AbelianHeights
