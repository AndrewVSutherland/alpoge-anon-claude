module
public import P.ThetaIntegralModels.ThetaConstants.ProdGt
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpEqExp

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

private def arithmeticAbelianHeights_251 {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem cexpEqExp_12 {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, cexpInProof τ (fun j => z j + c i j) (v i) =
      exp (arithmeticAbelianHeights_251 τ c fun i j => (v i j : ℂ)) *
        cexpInProof ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [cexpInProof, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold arithmeticAbelianHeights_251
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem sumIdentity_658 {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    arithmeticAbelianHeights_251 τ c W = arithmeticAbelianHeights_251 τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have hmcImpl : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold arithmeticAbelianHeights_251
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def cardEquivFin_2 {m M : ℕ} (β : Fin m → CharZeroDerivationRankGermData g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def arithmeticAbelianHeights_302 {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def arithmeticAbelianHeights_300 {m M : ℕ} (β : Fin m → CharZeroDerivationRankGermData g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def arithmeticAbelianHeights_276 {m M : ℕ} (β : Fin m → CharZeroDerivationRankGermData g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def expInProof_122 {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → CharZeroDerivationRankGermData g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (arithmeticAbelianHeights_251 τ (arithmeticAbelianHeights_276 β) fun i j => (arithmeticAbelianHeights_300 β x i j : ℂ))

private theorem sumIdentity_514 {m M : ℕ} (hM : 0 < M) (β : Fin m → CharZeroDerivationRankGermData g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, arithmeticAbelianHeights_300 β x i j = (cardEquivFin_2 β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [arithmeticAbelianHeights_300, cardEquivFin_2]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem powIdentity_734 {m M : ℕ} (β : Fin m → CharZeroDerivationRankGermData g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    cardEquivFin_2 β (arithmeticAbelianHeights_302 M x k) j = cardEquivFin_2 β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [cardEquivFin_2, arithmeticAbelianHeights_302, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem expIdentity_267 {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → CharZeroDerivationRankGermData g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    expInProof_122 τ β (arithmeticAbelianHeights_302 M x k) = expInProof_122 τ β x := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ arithmeticAbelianHeights_276 β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, arithmeticAbelianHeights_276]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold expInProof_122
  rw [sumIdentity_658 hm.ne' τ (arithmeticAbelianHeights_276 β) (fun i j => (arithmeticAbelianHeights_300 β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [arithmeticAbelianHeights_300, arithmeticAbelianHeights_302, Pi.add_apply]
    push_cast
    ring

private def toNatEmodNonneg {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem emodNonnegNeEq {N : ℕ} (hN : 0 < N) (x : ℤ) : ((toNatEmodNonneg hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem addIdentity_1009 {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem addEqK {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def subalgebraMvPolynomial_3 {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → CharZeroDerivationRankGermData g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // cardEquivFin_2 β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => toNatEmodNonneg hN (cardEquivFin_2 β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨arithmeticAbelianHeights_302 M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((toNatEmodNonneg hN (cardEquivFin_2 β (arithmeticAbelianHeights_302 M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [emodNonnegNeEq, powIdentity_734, congrFun p.1.2 j]
      exact addIdentity_1009 (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨arithmeticAbelianHeights_302 M x.1 (fun j => -(cardEquivFin_2 β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => toNatEmodNonneg hN (cardEquivFin_2 β x.1 j)) = u := x.2
      rw [powIdentity_734, ← congrFun hx j, emodNonnegNeEq, Int.emod_def]
      ring⟩,
    fun j => cardEquivFin_2 β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, cardEquivFin_2 β (arithmeticAbelianHeights_302 M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [powIdentity_734, congrFun hx j]
      exact addEqK (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [arithmeticAbelianHeights_302, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [arithmeticAbelianHeights_302]
    ring)

private theorem siegel_10 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    SiegelImpl ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hmapImpl : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [hmapImpl]
  exact hτ.2.smul (by positivity)

theorem prodCexpIdentity_3 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (β : Fin m → CharZeroDerivationRankGermData g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, prodCexp 0 M τ z (β i) =
      ∑ u, l u * prodCexp_3 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // cardEquivFin_2 β x = fun j => ((u j : ℕ) : ℤ)}, expInProof_122 τ β x.1, fun z => ?_⟩
  have hInrIdentity_2 := siegel_10 hm hτ
  obtain ⟨hsum, hnorm⟩ := prodGt_14 m
    (fun i (n : Fin g → ℤ) => cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (prodGt_4 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + arithmeticAbelianHeights_276 β i j)).congr fun n => by simp [prodInProof]
  have hsum' : HasSum (fun x => ∏ i, cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j) (arithmeticAbelianHeights_300 β x i))
      (∏ i, ∑' n : Fin g → ℤ, cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have hIdealIdentity_12 : Summable fun x =>
      ‖∏ i, cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j) (arithmeticAbelianHeights_300 β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j) (arithmeticAbelianHeights_300 β x i) =
      expInProof_122 τ β x * cexpInProof ((m : ℂ)⁻¹ • τ) z fun j => (cardEquivFin_2 β x j : ℝ) / M := fun x => by
    rw [cexpEqExp_12]
    congr 2
    funext j
    exact sumIdentity_514 hM β x j
  have hL : ∏ i, prodCexp 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [prodCexp, prodCexp_2, prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul,
      arithmeticAbelianHeights_276]
  rw [hL, (hsum'.tsum_fiberwise fun x j => toNatEmodNonneg hN (cardEquivFin_2 β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (subalgebraMvPolynomial_3 hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖cexpInProof ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (prodGt_17 0 (by positivity : 0 < m * M) hInrIdentity_2 (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [prodInProof]
  have hNeInProof : cexpInProof ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // cardEquivFin_2 β x = fun j => ((u j : ℕ) : ℤ)} => ‖expInProof_122 τ β x.1‖ := by
    refine ((hIdealIdentity_12.comp_injective Subtype.val_injective).div_const
      ‖cexpInProof ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (cardEquivFin_2 β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 hNeInProof), mul_one]
  unfold prodCexp_3
  simp only [prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, cexpInProof τ (fun j => z j + arithmeticAbelianHeights_276 β i j) (arithmeticAbelianHeights_300 β (arithmeticAbelianHeights_302 M p.1.1 p.2) i) = _
  rw [hA, expIdentity_267 hm hM]
  congr 2
  funext j
  rw [powIdentity_734, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end Arithmetic.AbelianHeights
