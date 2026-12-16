module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace CorollariesCondition_32

open EisensteinSeries Filter Topology Matrix

abbrev EquivPermCarrier (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem zMODIffZMod_2 (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem eisSummandIdentity (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (zMODEisensteinSeries M ∣[(4 : ℤ)] σ) τ = ∑' v : EquivPermCarrier M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, zMODEisensteinSeries, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def upperHalfPlane_5 (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem eisSummandEqNormSq (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem normSqEqPow_3 (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * upperHalfPlane_5 n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [upperHalfPlane_5, Complex.normSq_apply]
  ring

theorem eisSummandBound_2 (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (upperHalfPlane_5 n)‖ ≤ ‖eisSummand 4 w (upperHalfPlane_5 0)‖ := by
  rw [eisSummandEqNormSq, eisSummandEqNormSq, normSqEqPow_3, normSqEqPow_3]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def toAffinePoint_25 (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem tendstoGtEisSummand (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (upperHalfPlane_5 n)) atTop (𝓝 (toAffinePoint_25 w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, toAffinePoint_25, h, _root_.zpow_neg]
  simp only [toAffinePoint_25, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [eisSummandEqNormSq, normSqEqPow_3]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem matrixGt_68 (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem summableGtEisSummand (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : EquivPermCarrier M => ‖eisSummand 4 (v.1 ᵥ* σ) (upperHalfPlane_5 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (upperHalfPlane_5 0)).comp_injective
    ((matrixGt_68 σ).comp Subtype.val_injective)

theorem eisSummandBound (w : Fin 2 → ℤ) : toAffinePoint_25 w ≤ ‖eisSummand 4 w (upperHalfPlane_5 0)‖ := by
  rw [toAffinePoint_25]
  split_ifs with h
  · rw [eisSummandEqNormSq, normSqEqPow_3, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem valueNonneg_314 (w : Fin 2 → ℤ) : 0 ≤ toAffinePoint_25 w := by
  rw [toAffinePoint_25]
  split_ifs <;> positivity

noncomputable def subNeZeroFinitePlace (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : EquivPermCarrier M, toAffinePoint_25 (v.1 ᵥ* σ)

theorem summableGt_8 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : EquivPermCarrier M => toAffinePoint_25 (v.1 ᵥ* σ) :=
  (summableGtEisSummand M σ).of_nonneg_of_le (fun _ => valueNonneg_314 _) (fun _ => eisSummandBound _)

theorem tendstoGtAtTop_110 (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (zMODEisensteinSeries M ∣[(4 : ℤ)] σ) (upperHalfPlane_5 n)) atTop
      (𝓝 (subNeZeroFinitePlace M σ : ℂ)) := by
  simp_rw [eisSummandIdentity, subNeZeroFinitePlace, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (summableGtEisSummand M σ)
    (fun v => tendstoGtEisSummand _)
    (Eventually.of_forall fun n v => eisSummandBound_2 _ n)


theorem detEqOne_3 (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem zMODIff (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [zMODIffZMod_2, zMODIffZMod_2]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def eisSummandInProof_3 (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem matrixIdentity_943 (σ : SL(2, ℤ)) (t : ℤ) :
    (t • eisSummandInProof_3 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [eisSummandInProof_3, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [eisSummandInProof_3, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * detEqOne_3 σ

theorem powIdentity_756 (t : ℤ) : toAffinePoint_25 ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [toAffinePoint_25]

theorem vEqMatrix_2 (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • eisSummandInProof_3 σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have hdetImpl := detEqOne_3 σ
  ext i
  fin_cases i
  · simp [eisSummandInProof_3]
    linear_combination σ 1 1 * h - v 0 * hdetImpl
  · simp [eisSummandInProof_3]
    linear_combination -(σ 0 1) * h - v 1 * hdetImpl

theorem zMODZMODIffLe (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ subNeZeroFinitePlace M σ := by
  have hu : eisSummandInProof_3 σ 0 ≡ 1 [ZMOD M] ∨ eisSummandInProof_3 σ 0 ≡ -1 [ZMOD M] := by
    rw [show eisSummandInProof_3 σ 0 = -σ 1 0 from rfl, zMODIff]
    exact h
  have hvImpl : (-eisSummandInProof_3 σ) 0 ≡ 1 [ZMOD M] ∨ (-eisSummandInProof_3 σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-eisSummandInProof_3 σ) 0 = σ 1 0 by simp [eisSummandInProof_3]]
    exact h
  have hpq : (⟨eisSummandInProof_3 σ, hu⟩ : EquivPermCarrier M) ≠ ⟨-eisSummandInProof_3 σ, hvImpl⟩ := by
    intro hpq
    have h0 := congrArg (fun x : EquivPermCarrier M => x.1 0) hpq
    have h1 := congrArg (fun x : EquivPermCarrier M => x.1 1) hpq
    simp only [eisSummandInProof_3, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h10Impl : σ 1 0 = 0 := by omega
    have h00Impl : σ 0 0 = 0 := by omega
    have := detEqOne_3 σ
    rw [h10Impl, h00Impl] at this
    simp at this
  have hsum := (summableGt_8 M σ).sum_le_tsum {⟨eisSummandInProof_3 σ, hu⟩, ⟨-eisSummandInProof_3 σ, hvImpl⟩}
    (fun _ _ => valueNonneg_314 _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : eisSummandInProof_3 σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using matrixIdentity_943 σ 1
  have e2 : (-eisSummandInProof_3 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using matrixIdentity_943 σ (-1)
  simp only [e1, e2, powIdentity_756] at hsum
  norm_num at hsum
  exact hsum

theorem hasSumGtPow_8 :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have hLtOfLeOfLtIdentity_9 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have hMoveIdentity_2 : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [hLtOfLeOfLtIdentity_9]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [hMoveIdentity_2]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem zMODIndicatorLt (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : subNeZeroFinitePlace M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => toAffinePoint_25 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : subNeZeroFinitePlace M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => toAffinePoint_25 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : eisSummandInProof_3 σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [eisSummandInProof_3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := detEqOne_3 σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • eisSummandInProof_3 σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • eisSummandInProof_3 σ := by
    intro v hvImpl
    rw [Function.mem_support, hF, Set.indicator_apply] at hvImpl
    split_ifs at hvImpl with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact hvImpl (by simp [toAffinePoint_25, h0])
      exact ⟨_, (vEqMatrix_2 σ v h0).symm⟩
    · exact absurd rfl hvImpl
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • eisSummandInProof_3 σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have mulIdentity_8 : Summable k := hasSumGtPow_8.summable
  set k1Impl : ℤ → ℝ := fun t => if t = 1 then 0 else k t with hk1Impl
  set k2Impl : ℤ → ℝ := fun t => if t = -1 then 0 else k1Impl t with hk2Impl
  have hSummableEqMulIdentity : Summable k1Impl := mulIdentity_8.of_nonneg_of_le (fun t => by simp only [hk1Impl, hk]; split_ifs <;> positivity)
    (fun t => by simp only [hk1Impl, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have hSummableEqOfNonnegOfLe : Summable k2Impl := hSummableEqMulIdentity.of_nonneg_of_le
    (fun t => by simp only [hk2Impl, hk1Impl, hk]; split_ifs <;> positivity)
    (fun t => by simp only [hk2Impl, hk1Impl, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have htermImpl : ∀ t : ℤ, F (t • eisSummandInProof_3 σ) ≤ k2Impl t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [matrixIdentity_943, powIdentity_756]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, eisSummandInProof_3, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [hk2Impl, hk1Impl, hk]
      split_ifs with ht1Impl ht2Impl
      · subst ht1Impl
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst ht2Impl
        rw [one_mul, zMODIff] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [hk2Impl, hk1Impl, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • eisSummandInProof_3 σ) := hSummableEqOfNonnegOfLe.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => valueNonneg_314 _) _) htermImpl
  have hle : subNeZeroFinitePlace M σ ≤ ∑' t, k2Impl t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum htermImpl hSummableEqOfNonnegOfLe
  have e1 := mulIdentity_8.tsum_eq_add_tsum_ite 1
  have e2 := hSummableEqMulIdentity.tsum_eq_add_tsum_ite (-1)
  have hEisSummand : k 1 = 1 := by simp [hk]
  have hEisSummand_3 : k1Impl (-1) = 1 := by norm_num [hk1Impl, hk]
  have hEisSummand_2 : (fun n => if n = (1 : ℤ) then 0 else k n) = k1Impl := rfl
  have hEisSummand_4 : (fun n => if n = (-1 : ℤ) then 0 else k1Impl n) = k2Impl := rfl
  rw [hEisSummand_2] at e1
  rw [hEisSummand_4] at e2
  rw [hasSumGtPow_8.tsum_eq, hEisSummand] at e1
  rw [hEisSummand_3] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem matrixZMOD (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (hvImpl : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [zMODIffZMod_2] at hvImpl ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using hvImpl
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases hvImpl with hvImpl | hvImpl <;> simp [hvImpl]

theorem impSubgroupMem {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def toFunMatrix_2 (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    EquivPermCarrier M ≃ EquivPermCarrier M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), matrixZMOD M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), matrixZMOD M (impSubgroupMem hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end CorollariesCondition_32

open CorollariesCondition_32 in
theorem keySlashAction : CorollariesCondition_32 := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), subNeZeroFinitePlace M (γ * σ) = subNeZeroFinitePlace M σ := fun σ => by
      have h1 := tendstoGtAtTop_110 M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (tendstoGtAtTop_110 M σ)
    have mulLeAdd : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ subNeZeroFinitePlace M σ := zMODZMODIffLe M σ (Or.inl (by rw [hσ]))
      have hAlgebraMapIdentity_146 : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra hNeInProof
      rw [← hAlgebraMapIdentity_146] at hNeInProof
      have := zMODIndicatorLt M (γ * σ) hNeInProof
      rw [key] at this
      linarith
    have hA := mulLeAdd 0
    have hB := mulLeAdd 1
    have hC := mulLeAdd 2
    rw [zMODIffZMod_2] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have hdetImpl := congrArg (Int.cast : ℤ → ZMod M) (detEqOne_3 γ)
    push_cast at hdetImpl
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination hdetImpl - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination hdetImpl - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [eisSummandIdentity, zMODEisensteinSeries]
    exact (toFunMatrix_2 M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end Corollaries
