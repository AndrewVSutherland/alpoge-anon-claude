module
public import P.ThetaIntegralModels.ThetaConstants.SumGtAdd
public import P.ThetaIntegralModels.ThetaConstants.ProdGt

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem prodGt_14 {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, hIhc⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 hIhc]
      exact (summable_mul_of_summable_norm h0 hIhc).hasSum
    have hs := Summable.mul_norm h0 hIhc
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have hprodImpl : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have hfunImpl : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext hprodImpl
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (hprodImpl p)
    exact ⟨e.hasSum_iff.mp (hfunImpl ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem cexpGt_3 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, cexpInProof τ (z i) fun j => n i j + a i j)
      (prodCexp_5 0 τ a z) := by
  have h := (prodGt_14 4 (fun i (n : Fin g → ℤ) => cexpInProof τ (z i) fun j => n j + a i j)
    fun i => (prodGt_4 0 hτ (a i) (z i)).congr fun n => by simp [prodInProof]).1
  convert h using 1
  simp only [prodCexp_5, prodCexp_2, prodInProof, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem sumIdentity_482 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, matrixInProof_215 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, matrixInProof_215 i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, matrixInProof_215]
  ring

private theorem sumIdentity_726 (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, matrixInProof_215 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, matrixInProof_215]
  ring

private theorem cexpIdentity_23 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, cexpInProof τ (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * w k j)
        (fun j => ∑ k, matrixInProof_215 i k * v k j) =
      ∏ i, cexpInProof τ (w i) (v i) := by
  simp only [cexpInProof, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sumIdentity_482,
    sumIdentity_726]

private theorem cexpIdentity_36 (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    cexpInProof τ (z + c) u =
      cexpInProof τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [cexpInProof, cexpInProof, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem cexpIdentity_30 (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    expInProof_39 a β *
        ∏ i, cexpInProof τ (matrixInProof_250 z β i) (fun j => (m i j : ℝ) + matrixInProof_269 a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, cexpInProof τ (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixInProof_215 i k * a k j)) := by
  have hargImpl : ∀ i, matrixInProof_250 z β i =
      (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + matrixInProof_269 a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixInProof_215 i k * a k j :=
    fun i => funext fun j => by rw [matrixInProof_269]; ring
  simp only [hargImpl, hshift, cexpIdentity_36, Finset.prod_mul_distrib, ← Complex.exp_sum,
    expInProof_39]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have hLtInProof_10 : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [hLtInProof_10]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [matrixInProof_215]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem summableCexpEq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    prodCexp_5 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      expInProof_39 a β * prodCexp_5 0 τ (matrixInProof_269 a α) (matrixInProof_250 z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, cexpInProof τ (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixInProof_215 i k * a k j) := fun α =>
    (cexpGt_3 hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixInProof_215 i k * a k j)
      fun i j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := sumGtAdd (fun x => ∏ i, cexpInProof τ (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j)
    fun j => x i j + ∑ k, matrixInProof_215 i k * a k j) hF
  beta_reduce at key
  rw [← (cexpGt_3 hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, cexpInProof τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, cexpInProof τ (fun j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j)
          (fun j => ∑ k, matrixInProof_215 i k * (n k j : ℝ) + ∑ k, matrixInProof_215 i k * a k j) :=
        tsum_congr fun n =>
          (cexpIdentity_23 τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (cexpGt_3 hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (cexpIdentity_30 τ a z α β m).symm

end Arithmetic.AbelianHeights
