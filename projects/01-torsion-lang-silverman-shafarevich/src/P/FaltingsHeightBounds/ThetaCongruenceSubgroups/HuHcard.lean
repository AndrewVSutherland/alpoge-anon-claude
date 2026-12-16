module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def expInProof_18 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((eqnInProof n + α) ⬝ᵥ τ *ᵥ (eqnInProof n + α)) +
    2 * Real.pi * I * ((eqnInProof n + α) ⬝ᵥ (z + β)))

def arithmeticAbelianHeights_12 (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem expIdentity_22 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ z c = expInProof_18 τ (arithmeticAbelianHeights_12 M c.1) (arithmeticAbelianHeights_12 M c.2) z := by
  unfold expInProof_2 expInProof_18
  rfl

theorem expIdentity_28 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : expInProof_18 τ (α + eqnInProof k) β z = expInProof_18 τ α β z := by
  unfold expInProof_18
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((eqnInProof n + α) ⬝ᵥ τ *ᵥ (eqnInProof n + α)) +
      2 * Real.pi * I * ((eqnInProof n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : eqnInProof (n + k) + α = eqnInProof n + (α + eqnInProof k) := by
    ext j; simp [eqnInProof]; ring
  rw [this]

theorem expIdentity_30 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : expInProof_18 τ α (β + eqnInProof l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ eqnInProof l)) * expInProof_18 τ α β z := by
  unfold expInProof_18
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (eqnInProof n ⬝ᵥ eqnInProof l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [eqnInProof, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((eqnInProof n + α) ⬝ᵥ τ *ᵥ (eqnInProof n + α)) +
        2 * Real.pi * I * ((eqnInProof n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ eqnInProof l)) *
        exp (2 * Real.pi * I * (eqnInProof n ⬝ᵥ eqnInProof l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem dotProductMulVecDotProductCommEq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem expIdentity_33 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : expInProof_18 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        expInProof_18 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold expInProof_18
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := dotProductMulVecDotProductCommEq hτ α (eqnInProof n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem expIdentity_66 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : expInProof_18 τ α β (z + eqnInProof n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ eqnInProof n)) * expInProof_18 τ α β z := by
  rw [← expIdentity_30]
  have hz : z + eqnInProof n + β = z + (β + eqnInProof n) := by abel
  unfold expInProof_18
  rw [hz]

theorem expIdentity_69 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : expInProof_18 τ α β (z + τ *ᵥ eqnInProof n) =
      exp (-(Real.pi * I * (eqnInProof n ⬝ᵥ τ *ᵥ eqnInProof n)) -
        2 * Real.pi * I * (eqnInProof n ⬝ᵥ (z + β))) * expInProof_18 τ α β z := by
  unfold expInProof_18
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (eqnInProof n ⬝ᵥ τ *ᵥ eqnInProof n)) -
        2 * Real.pi * I * (eqnInProof n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((eqnInProof m + α) ⬝ᵥ τ *ᵥ (eqnInProof m + α)) +
        2 * Real.pi * I * ((eqnInProof m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have hvImpl : eqnInProof (m + n) = eqnInProof m + eqnInProof n := by
    ext j; simp [eqnInProof]
  have h1 := dotProductMulVecDotProductCommEq hτ (eqnInProof m) (eqnInProof n)
  have h2 := dotProductMulVecDotProductCommEq hτ α (eqnInProof n)
  rw [hvImpl]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma expIdentity_193 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    expInProof_32 1 τ u = expInProof_18 τ 0 0 := by
  ext z
  unfold expInProof_32 expInProof_18
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((eqnInProof m + 0) ⬝ᵥ τ *ᵥ (eqnInProof m + 0)) +
      2 * Real.pi * I * ((eqnInProof m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = eqnInProof (m + u) := by
    ext j; simp [eqnInProof]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma rangeEqExp_2 (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (expInProof_32 1 τ) = {expInProof_18 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, expIdentity_193]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem expIdentity_62 (hspanImpl : MatrixSiegelCondition_43) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + eqnInProof n) = exp (2 * Real.pi * I * (α ⬝ᵥ eqnInProof n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ eqnInProof n) =
      exp (-(Real.pi * I * (eqnInProof n ⬝ᵥ τ *ᵥ eqnInProof n)) -
        2 * Real.pi * I * (eqnInProof n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * expInProof_18 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have hlinImpl : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((hlinImpl.const_mul _).const_add _).neg.cexp.mul hf'
  have hlev : DifferentiableExpCondition_4 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + eqnInProof m - e - β = (w - e - β) + eqnInProof m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ eqnInProof m - e - β = (w - e - β) + τ *ᵥ eqnInProof m := by abel
      have hs := dotProductMulVecDotProductCommEq hτ.1 α (eqnInProof m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := hspanImpl g 1 τ one_pos hτ h hlev
  rw [rangeEqExp_2, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [expIdentity_33 hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def huHcard (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma huHcardIdentity_16 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((huHcard M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [huHcard]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma huHcardIdentity_15 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      arithmeticAbelianHeights_12 M (huHcard M hM u) + eqnInProof (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [arithmeticAbelianHeights_12, eqnInProof, huHcardIdentity_16]
  rw [hu]
  field_simp

theorem expIdentity_91 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    expInProof_18 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (arithmeticAbelianHeights_12 M (huHcard M hM u) ⬝ᵥ eqnInProof (fun j => v j / (M : ℤ)))) *
        expInProof_2 M τ z (huHcard M hM u, huHcard M hM v) := by
  rw [huHcardIdentity_15 M hM u, huHcardIdentity_15 M hM v,
    expIdentity_28, expIdentity_30, expIdentity_22]

theorem differentiableGt_12 (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (expInProof_18 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : expInProof_18 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (arithmeticAbelianHeights_12 M (huHcard M hM u) ⬝ᵥ eqnInProof (fun j => v j / (M : ℤ)))) *
        expInProof_2 M τ z (huHcard M hM u, huHcard M hM v) := by
    ext z; exact expIdentity_91 M hM τ u v z
  rw [h]
  exact (ExistsPartitionApproximatesLinearTheory.differentiableGt hτ.2 _).const_mul _

theorem differentiableGtExp (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      expInProof_18 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (differentiableGt_12 M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end Arithmetic.AbelianHeights
