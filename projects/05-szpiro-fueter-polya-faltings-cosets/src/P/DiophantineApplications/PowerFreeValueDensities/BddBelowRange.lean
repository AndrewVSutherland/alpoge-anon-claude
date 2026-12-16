module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3
public import P.DiophantineApplications.PowerFreeValueDensities.SubGtIcc
public import P.DiophantineApplications.PowerFreeValueDensities.RangeFilter

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Finset

variable {n : ℕ}

private lemma subEqPow_6 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma powBoundInProof_941 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvRootCountMod F q ≤ q ^ n := by
  unfold mvRootCountMod
  rw [← subEqPow_6 q]
  exact card_filter_le _ _

private lemma valueNonneg_256 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ powerFreeLocalFactor F k p := by
  unfold powerFreeLocalFactor
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvRootCountMod F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := powBoundInProof_941 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma rangeFilterNonneg_2 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ powerFreePartialProduct F k z :=
  prod_nonneg fun _ hp => valueNonneg_256 F k (mem_filter.1 hp).2

private lemma qDvdMvPolynomial_2 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma qDvdMvPolynomial (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply qDvdMvPolynomial_2
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def rangeFilter_41 (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma rangeFilterPos (k w : ℕ) : 0 < rangeFilter_41 k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def RangeFilterCondition_2 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma iccRangeFilter (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (hCardBound_12 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | RangeFilterCondition_2 F k w x} : ℝ) -
        powerFreePartialProduct F k w * #(Icc a b)| ≤
      2 * n * rangeFilter_41 k w / L * #(Icc a b) := by
  have hQPos := rangeFilterPos k w
  have hDvdTrans : ∀ (x : Fin n → ℤ) (i : Fin n),
      RangeFilterCondition_2 F k w (x + Pi.single i (rangeFilter_41 k w : ℤ)) ↔
        RangeFilterCondition_2 F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (qDvdMvPolynomial F (rangeFilter_41 k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (rangeFilter_41 k w : ℤ) - 1) |
      RangeFilterCondition_2 F k w x} : ℝ) =
      (rangeFilter_41 k w : ℝ) ^ n * powerFreePartialProduct F k w := by
    unfold RangeFilterCondition_2 rangeFilter_41
    convert rangeFilter_16 n F k w
  have hNatDegreeEqLeAntisymm : (0 : ℝ) < (rangeFilter_41 k w : ℝ) ^ n := pow_pos (by exact_mod_cast hQPos) n
  have shiftInProof_6 := subGtIcc n _ _ hQPos hDvdTrans a b L hL hCardBound_12
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hNatDegreeEqLeAntisymm.ne', mul_comm (#(Icc a b) : ℝ)] at shiftInProof_6
  exact shiftInProof_6

open scoped Classical in
private lemma iccBound_24 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | RangeFilterCondition_2 F k z x} ≤
      #{x ∈ Icc a b | RangeFilterCondition_2 F k w x} + iccFilter F z a b := by
  unfold iccFilter
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : RangeFilterCondition_2 F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold RangeFilterCondition_2 at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨hAevalEqPow, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma rpowLeRpowOfExponentLeRpowOneGt {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    IsWideBox (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have hL1Impl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le hL1Impl hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma rangeFilterBound_7 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsWideBox X η lo hi →
      (iccFilter F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    powerFreePartialProduct F k z - powerFreePartialProduct F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := powerFreePartialProduct F k z - powerFreePartialProduct F k w - δ with hPowIdentity_24
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * rangeFilter_41 k z + 2 * n * rangeFilter_41 k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have hL1Impl : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have logInProof_160 : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have hlocMon : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have hAbsPosIdentity : (0 : ℝ) < L := by linarith
  have hOneLeLog_2 : 1 ≤ L := by exact_mod_cast hL1Impl.le
  have hCardBound_12 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have mvPolynomialCastRingHom_6 := abs_le.1 (iccRangeFilter F k z 0 (fun _ => (L : ℤ)) L hAbsPosIdentity hCardBound_12)
  have hMem_22 := abs_le.1 (iccRangeFilter F k w 0 (fun _ => (L : ℤ)) L hAbsPosIdentity hCardBound_12)
  have hAddOrderOfEqN := hT L logInProof_160 0 (fun _ => (L : ℤ)) (rpowLeRpowOfExponentLeRpowOneGt hOneLeLog_2 hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | RangeFilterCondition_2 F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | RangeFilterCondition_2 F k w x} +
        iccFilter F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast iccBound_24 F hk 0 (fun _ => (L : ℤ))
  have hNpos : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have hkeyImpl : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * rangeFilter_41 k z / L * N + 2 * n * rangeFilter_41 k w / L * N := by
      rw [hM]
      ring
    rw [e, hPowIdentity_24]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right hkeyImpl hNpos
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 hlocMon
  have h3 : M / L < ε := (div_lt_iff₀ hAbsPosIdentity).2 (by linarith)
  linarith

theorem bddBelowRange_3 : MvPolynomialIccFilterCondition := by
  intro n F k z δ η X₁ hk _ hOneBound_22 hT
  have hbdd : BddBelow (Set.range fun w => powerFreePartialProduct F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact rangeFilterNonneg_2 F k w⟩
  have hlowImpl : powerFreePartialProduct F k z - δ ≤ mvPowerFreeDensity F k := by
    unfold mvPowerFreeDensity
    refine le_ciInf fun w => ?_
    have h := rangeFilterBound_7 F (w := w) hk hOneBound_22 hT
    linarith
  have hupImpl : mvPowerFreeDensity F k ≤ powerFreePartialProduct F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end Corollaries.PowerFreeValues
