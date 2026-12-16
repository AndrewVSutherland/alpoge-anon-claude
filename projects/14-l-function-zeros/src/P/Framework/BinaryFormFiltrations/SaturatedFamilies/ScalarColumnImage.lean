module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.HAVal
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem algebraicClosureLePow {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have hNeInProof : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty hNeInProof (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure ComplIsComplStepRevData (M : FiniteMassSubmoduleSystem.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  revInProof_3 : IsIntegerStepWithin x₀ R
  isIntegralIff : IsIntegerStepWithin x' R
  revInProof : IsIntegerStepWithin x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace ComplIsComplStepRevData
variable (T : ComplIsComplStepRevData M)

def rangeBound (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem rangeBoundNeZero (v : Fin 3) : (rangeBound K v).det ≠ 0 := by
  fin_cases v <;> simp [rangeBound, Matrix.det_fin_two]

theorem pairwiseNeRangeBound : Pairwise fun v w => rangeBound K v 0 0 * rangeBound K w 0 1 ≠ rangeBound K v 0 1 * rangeBound K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [rangeBound] at hvw ⊢

theorem finCasesExacts_6 (v : Fin 3) : IsIntegerStepWithin (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.revInProof_3, T.isIntegralIff, T.revInProof]

def valuationLePow_3 : Data M 3 := ⟨rangeBound K, rangeBoundNeZero, pairwiseNeRangeBound, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.finCasesExacts_6⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotoneInProof_5 : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem monotoneInProof_36 : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem mulIdentity_350 : T.valuationLePow_3.sumR = 3 * T.R := by
  simp [Data.sumR, valuationLePow_3]

theorem subEqBot_21 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem addEqZero_13 : T.x₀.firstMoment + T.x'.firstMoment = 0 := by
  have h : T.x₀.IsOpposite T.x' := L2Filtration.matrixInProof_166 dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.revInProof_3.1 a, T.isIntegralIff.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.eNNRealLeBall]
  ring

theorem arithmeticActionEqRev (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction M.W (symPowMatrix (rangeBound K 1) e) y i = y i.rev := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [symPowMatrix, rangeBound, rowPolynomial, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [symPowMatrix, rangeBound, rowPolynomial, coeff_X_pow, this]
  · simp

theorem aevalIdentityEqOne_2 (e : ℕ) : aevalIdentity_6 K e * symPowMatrix (rangeBound K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [aevalIdentity_6, symPowMatrix, rangeBound, rowPolynomial, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem aevalIdentityLeRangeBound (e : ℕ) : T.valuationLePow_3.sections e ≤ mvPowerSeries_2 T.A T.A' T.P e T.R := by
  have hvImpl : ∀ v, T.valuationLePow_3.sections e ≤ (piSubspace fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (symPowMatrix (rangeBound K v) e) := fun v => iInf_le _ v
  have h0 : symPowMatrix (rangeBound K 0) e = 1 := by
    ext i j
    simp [symPowMatrix, rangeBound, rowPolynomial, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := SubmoduleSystem.Sub.specIffTop.1 (SubmoduleSystem.Sub.iffIffConst.1 (hvImpl 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := SubmoduleSystem.Sub.specIffTop.1 (SubmoduleSystem.Sub.iffIffConst.1 (hvImpl 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := SubmoduleSystem.Sub.specIffTop.1 (SubmoduleSystem.Sub.iffIffConst.1 (hvImpl 2) hf)
  rw [h0, arithmeticActionEqEval] at e₀
  subst e₀
  refine SubmoduleSystem.Sub.iffIff.2 ⟨(iffEquivIdentity _ _).2 fun i => SubmoduleSystem.Sub.iffIff.2 ⟨(iffEquivIdentity _ _).1 h₀ i, ?_⟩,
    SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ?_⟩
  · have h := (iffEquivIdentity _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, arithmeticActionEqRev]
    exact h
  · rw [← e₂, ← arithmeticActionIdentity, aevalIdentityEqOne_2, arithmeticActionEqEval]
    refine (iffEquivIdentity _ _).2 fun j => ?_
    have h := (iffEquivIdentity _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def scalarColumnImage (s d : ℕ) : ℝ := rank (T.P (T.R - s)) - rank (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem scalarColumnImageNonneg (s d : ℕ) : 0 ≤ T.scalarColumnImage s d := sub_nonneg.2 (powLePowLeftSuccLeSuccLe (valBound _ _))

def logDet (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, rank (T.x₁.step ((3 * T.R : ℕ) - j)) - rank (T.valuationLePow_3.sections e)

theorem logDetNonneg {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.logDet e := by
  have h0 : T.valuationLePow_3.sections e = ⊥ :=
    eq_bot_iff.2 ((T.aevalIdentityLeRangeBound e).trans (botIdentity_22 (fun i hi => T.subEqBot_21 he hi) _).le)
  rw [logDet, h0, FiniteMassSubmoduleSystem.rank_bot, sub_zero]
  exact Finset.sum_nonneg fun _ _ => valueNonneg_5 _

theorem rangeLeLogDet (t : ℕ) : ∑ s ∈ Finset.range t, T.scalarColumnImage s (t - s) ≤ T.logDet (2 * T.R + t) := by
  have hS := addLeRange T.monotoneInProof_5 T.monotoneInProof_36 (P := T.P) (e := 2 * T.R)
    (fun i hi => T.subEqBot_21 le_rfl hi) t (T.R : ℤ)
  have hG := powLePowLeftSuccLeSuccLe (T.aevalIdentityLeRangeBound (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, rank (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), rank (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => valueNonneg_5 _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [scalarColumnImage, logDet, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem rangeEqPow_12 {z : M.F} {ρ : ℕ} (hz : IsIntegerStepWithin z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), rank (z.step (ρ - j)) =
      (radius z ^ 2 + (2 * ρ + 1) * z.firstMoment + ρ * (ρ + 1) * M.mass) / 2 := by
  let D : Data M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.sumR = ρ := by simp [Data.sumR, D]
  have h2 : ∀ e, rank (D.sections e) = ∑ j ∈ Finset.range e, rank (z.step (ρ - j)) := fun e => by
    rw [D.rangeIdentity_12 hq, sumIdentitySumUnivOneEq D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.sumR), rank (D.sections (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.rangeEqSum hq, sumIdentitySumUnivOneEq D _ hq, hR]
      simp [D]

theorem rangeEqPow_3 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.logDet (e + 1) = (radius T.x₁ ^ 2 - radius (T.valuationLePow_3.saturatedFiltration.fiber q) ^ 2) / 2 := by
  have h1 := rangeEqPow_12 (T.revInProof.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.valuationLePow_3.rangeEqSum hq
  rw [T.mulIdentity_350] at h2
  have hm : ∑ v, (T.valuationLePow_3.z v).firstMoment = T.x₁.firstMoment := by
    rw [Fin.sum_univ_three]
    show T.x₀.firstMoment + T.x'.firstMoment + T.x₁.firstMoment = _
    linarith [T.addEqZero_13]
  simp only [logDet, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem scalarColumnImageStrictBound {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.scalarColumnImage (s₀ + a) (u + 1) ≤ (radius T.x₁ ^ 2 - radius (T.valuationLePow_3.saturatedFiltration.fiber q) ^ 2) / 2 := by
  refine algebraicClosureLePow T.scalarColumnImageNonneg hW hT ?_
  rw [← T.rangeEqPow_3 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.logDetNonneg (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.rangeLeLogDet (t + 1)).trans_eq (by rw [add_assoc])

end ComplIsComplStepRevData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
