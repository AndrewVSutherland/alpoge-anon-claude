import P.EffectiveAbelianVarieties.QExpansionSystems.Adjugate

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5

open MvPolynomial Matrix Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight ExplicitAbelianVarieties QExpansionSystems ThetaCharacteristics.K
open scoped Nat

variable {g M s D : ℕ}

abbrev EvenCarrierCarrier (g M s D : ℕ) : Type :=
  (Fin s → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) × (Fin D → Fin s × (Fin g → EvenCarrier g M) × Fin g)

abbrev ArithmeticAbelianHeightsCarrier_6 (q : EvenCarrierCarrier g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def adjugateUniv (q : EvenCarrierCarrier g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : ArithmeticAbelianHeightsCarrier_6 q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * adjugateInProof_4 τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (ArithmeticAbelianHeightsCarrier_6 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * prodCexp (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * prodCexp ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem adjugateMemUniv (hH : MatrixSiegelCondition_96) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (q : EvenCarrierCarrier g M s D) (j : Fin s) :
    evalCexp τ (q.1 j) (∏ i with (q.2 i).1 = j, mvPolynomialInProof_264 τ (q.2 i).2) =
      ∑ x : ArithmeticAbelianHeightsCarrier_6 q j → Fin g, (∏ i, adjugateInProof_4 τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (ArithmeticAbelianHeightsCarrier_6 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (prodCexp (t.val.map x) M τ 0 (q.1 j).1 * prodCexp ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨hlinImpl, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ hlinImpl
  have hL : ∀ P, evalCexp τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [mvPolynomialEqAdjugate]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem powEqAdjugateUniv (hH : MatrixSiegelCondition_96) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (q : EvenCarrierCarrier g M s D) : (M : ℂ) ^ (g * D) * evalCexpMvPolynomial τ q = ∏ j, adjugateUniv q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) := by
    simp only [ArithmeticAbelianHeightsCarrier_6, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have hpowImpl : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [hpowImpl, evalCexpMvPolynomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [adjugateMemUniv hH hτ, adjugateUniv]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem cardLeMul_10 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def cardInProof_29 (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def cardInProof_41 (g D : ℕ) : ℕ := D * (cardInProof_29 g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem matrixGt_62 (e : EvenCarrier g M) (j : Fin g) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * prodCexp_4 (matrixInProof_94 M ξ) e j := by
  have h := matrixGtMultiset (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem matrixGtAdjugate (q : (Fin g → EvenCarrier g M) × Fin g) (l : Fin g) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (cardInProof_29 g) fun ξ => (M : ℂ) ^ (g - 1) * adjugateInProof_4 (matrixInProof_94 M ξ) q l := by
  have h := DegreeMvPowerSeriesCondition.det (H := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => prodCexp_4 (matrixInProof_94 M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (adjugateEqUpdateRow _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((DegreeMvPowerSeriesCondition.const (H := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((DegreeMvPowerSeriesCondition.mprInProof (H := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (matrixGt_62 (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem sumLeCard_16 {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem matrixGtAdjugateUniv (q : EvenCarrierCarrier g M s D) (j : Fin s) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (cardInProof_41 g D) fun ξ => adjugateUniv q j (matrixInProof_94 M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
  have hn : Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : ArithmeticAbelianHeightsCarrier_6 q j → Fin g, DegreeMvPowerSeriesCondition H (Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) * (cardInProof_29 g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * adjugateInProof_4 (matrixInProof_94 M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using DegreeMvPowerSeriesCondition.inlMemInr (s := Finset.univ) fun i _ => matrixGtAdjugate (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      DegreeMvPowerSeriesCondition H (D + 2 * g) fun ξ => (M : ℂ) ^ k * prodCexp u M (matrixInProof_94 M ξ) 0 c := by
    rintro u c k rfl hk
    exact (matrixGtMultiset u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : ArithmeticAbelianHeightsCarrier_6 q j → Fin g, DegreeMvPowerSeriesCondition H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (ArithmeticAbelianHeightsCarrier_6 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * prodCexp (t.val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            prodCexp ((Finset.univ \ t).val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (ArithmeticAbelianHeightsCarrier_6 q j)).powerset, DegreeMvPowerSeriesCondition H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * prodCexp (t.val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              prodCexp ((Finset.univ \ t).val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).mulGt_2 (hI _)).mono (le_of_eq (by ring))
    refine (DegreeMvPowerSeriesCondition.mprInProof hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : ArithmeticAbelianHeightsCarrier_6 q j → Fin g, DegreeMvPowerSeriesCondition H (cardInProof_41 g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * adjugateInProof_4 (matrixInProof_94 M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (ArithmeticAbelianHeightsCarrier_6 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * prodCexp (t.val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              prodCexp ((Finset.univ \ t).val.map x) M (matrixInProof_94 M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (cardInProof_29 g + Fintype.card (Sym2 (Fin g))) hn
    simp only [cardInProof_41]
    omega
  refine (DegreeMvPowerSeriesCondition.mprInProof fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [cardInProof_41]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem normLePow_20 (hK : 0 < K) (mvPowerSeriesPderiv : PhaseCondition_2 (1 / (K : ℝ)) Ω) (e : EvenCarrier g M) (j : Fin g) :
    ‖(M : ℂ) * prodCexp_4 Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := prodCexpLeMultiset (M := M) hK {j} e.1 mvPowerSeriesPderiv
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem adjugateLePow (hM : 0 < M) (hK : 0 < K) (mvPowerSeriesPderiv : PhaseCondition_2 (1 / (K : ℝ)) Ω)
    (q : (Fin g → EvenCarrier g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * adjugateInProof_4 Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [adjugateEqUpdateRow]
  refine matrixLeFactorial _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact normLePow_20 hK mvPowerSeriesPderiv _ _

theorem prodCexpLePow (hK : 0 < K) (mvPowerSeriesPderiv : PhaseCondition_2 (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : CharZeroDerivationRankGermData g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * prodCexp u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := prodCexpLeMultiset (M := M) hK u c mvPowerSeriesPderiv
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖prodCexp u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem adjugateUnivLePow (hM : 0 < M) (hK : 0 < K) (mvPowerSeriesPderiv : PhaseCondition_2 (1 / (K : ℝ)) Ω)
    (q : EvenCarrierCarrier g M s D) (j : Fin s) :
    ‖adjugateUniv q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set SubfieldExplicitInequalities : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set matrixInProof_2 : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have hNBound_5 : 1 ≤ SubfieldExplicitInequalities := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have hMatrixBound_9 : 0 ≤ matrixInProof_2 := by positivity
  rw [adjugateUniv]
  refine (sumLeCard_16 _ (B := SubfieldExplicitInequalities ^ D * (2 ^ D * matrixInProof_2 ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * adjugateInProof_4 Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : ArithmeticAbelianHeightsCarrier_6 q j, SubfieldExplicitInequalities := by
            gcongr with i
            exact adjugateLePow hM hK mvPowerSeriesPderiv _ _
        _ = SubfieldExplicitInequalities ^ Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ SubfieldExplicitInequalities ^ D := pow_le_pow_right₀ hNBound_5 hn
    · refine (sumLeCard_16 _ (B := matrixInProof_2 ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (prodCexpLePow hK mvPowerSeriesPderiv _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (prodCexpLePow hK mvPowerSeriesPderiv _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) hMatrixBound_9
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (ArithmeticAbelianHeightsCarrier_6 q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5
