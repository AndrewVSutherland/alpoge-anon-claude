import P.AbcPolynomialMethod.ExplicitFieldCounting.ExpConditionCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.BoundAbsLe
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.ExpConditionCondition_8
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Height Arithmetic.V.EffectiveForm
open Fintype (card)

def elimInProof_77 {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def mvPolynomialInProof_765 {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def filterAeval {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => filterInProof_3 y (v a) P / aeval y P

def minToNat (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem filterIdentity_33 {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    filterInProof_3 e v (p + q) = filterInProof_3 e v p + filterInProof_3 e v q := by
  simp [filterInProof_3, mul_add, Finset.sum_add_distrib]

theorem filterIdentity_27 {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    filterInProof_3 e (v - w) f = filterInProof_3 e v f - filterInProof_3 e w f := by
  simp [filterInProof_3, sub_mul, Finset.sum_sub_distrib]

theorem filterEqZero_7 {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : filterInProof_3 e v (C c) = 0 := by
  simp [filterInProof_3]

theorem filterIdentity_60 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : filterInProof_3 e v (X j) = v j := by
  unfold filterInProof_3
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem filterAevalEqFilter {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ filterAeval y v P = filterInProof_3 y (∑ a, z a • v a) P / aeval y P := by
  rw [CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.filterIdentity_14, Finset.sum_div]
  simp only [dotProduct, filterAeval, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aevalIdentity_796 (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (elimInProof_77 u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem filterIdentity_39 (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    filterInProof_3 (elimInProof_77 u y) w (rename some f) = filterInProof_3 y (w ∘ some) f :=
  CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.filterIdentity_8 (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aevalEqU_2 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (elimInProof_77 u y) (mvPolynomialInProof_765 ξ none) = u := by
  simp [mvPolynomialInProof_765, elimInProof_77]

omit [Fintype ι] in
theorem aevalIdentity_655 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimInProof_77 u y) (mvPolynomialInProof_765 ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aevalIdentity_796 u y (ξ i)

omit [Fintype ι] in
theorem aevalIdentity_702 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimInProof_77 u y) (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (elimInProof_77 u y) (rename some (ξ i) + X none) = _
  rw [map_add, aevalIdentity_796, aeval_X]; rfl

omit [Fintype ι] in
theorem aevalIdentity_473 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimInProof_77 u y) (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (elimInProof_77 u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aevalIdentity_796, aeval_C, map_one]

theorem filterIdentity_59 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    filterInProof_3 (elimInProof_77 u y) w (mvPolynomialInProof_765 ξ none) = w none :=
  filterIdentity_60 _ _ _

theorem filterIdentity_47 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    filterInProof_3 (elimInProof_77 u y) w (mvPolynomialInProof_765 ξ (some (Sum.inl i))) = filterInProof_3 y (w ∘ some) (ξ i) :=
  filterIdentity_39 u y w (ξ i)

theorem filterIdentity_46 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    filterInProof_3 (elimInProof_77 u y) w (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inl i)))) =
        filterInProof_3 y (w ∘ some) (ξ i) + w none := by
  show filterInProof_3 (elimInProof_77 u y) w (rename some (ξ i) + X none) = _
  rw [filterIdentity_33, filterIdentity_39, filterIdentity_60]

theorem filterIdentity_56 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    filterInProof_3 (elimInProof_77 u y) w (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inr i)))) =
        filterInProof_3 y (w ∘ some) (ξ i) := by
  show filterInProof_3 (elimInProof_77 u y) w (rename some (ξ i) + C 1) = _
  rw [filterIdentity_33, filterIdentity_39, filterEqZero_7, add_zero]

theorem logHeightEqLog_4 (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem xEqZero_46 {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have hd1Impl : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have hd0Impl : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one hd0Impl] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem padicNormLeOne_12 {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have memComplSingletonIff_2 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [memComplSingletonIff_2]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end ExpConditionCondition_8

open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Height Arithmetic.V.EffectiveForm
open Fintype (card)

open ExpConditionCondition_8 in
theorem hcountLeTrans : ExpConditionCondition_8 := by
  intro _ numInProof_5 overInProof_24 A m k M ρ C ι Φ _ _ y ξ t J inlStrictBound_2 hA hk hM hξ hy hJImpl hAckBoundEqMulLeOfLeOneLeft hcountImpl
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) hJImpl
  set n : ℕ := ⌈J⌉₊ with hn
  have realInProof_56 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hLogEqLogNonneg_9 := Real.log_two_lt_d9
  have hexpImpl : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right realInProof_56 (le_of_lt (lt_trans (by norm_num) hLogIdentity_3))]
  have hAddEqAddMem : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have hIntegrableGtMul_2 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left hAddEqAddMem _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, Bounded (2 ^ (3 * A + 2)) (mvPolynomialInProof_765 ξ o) := by
    have hX : Bounded (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hAddEqAddMem (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    have hC : Bounded (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree Nat.one_le_two_pow
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hIntegrableGtMul_2
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hξ i) _)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hAn
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename
              (hξ i) _) hX)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hAn
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename
              (hξ i) _) hC)
  have frameInProof_4 : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hPowEqPowLePowRight_190 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hFinrankIdentity : ∀ l, logHeight₁ (elimInProof_77 (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [logHeightEqLog_4]
      nlinarith [mul_le_mul_of_nonneg_left hLogEqLogNonneg_9.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right frameInProof_4 (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right hPowEqPowLePowRight_190 (by linarith))
  rcases overInProof_24 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (elimInProof_77 (2 ^ n) y)
      (mvPolynomialInProof_765 ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym hFinrankIdentity hJImpl with toNatInProof_17 | ⟨s, v, mulIdentity_8, hli, hfr⟩
  · exact Or.inl toNatInProof_17
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have hDominantModulusEqLtOfLeOfNe : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) hcountImpl
  have algebraMapInProof_148 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at hDominantModulusEqLtOfLeOfNe
      exact absurd hDominantModulusEqLtOfLeOfNe (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have hCountablePolynomialIdentity : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [hAckBoundEqMulLeOfLeOneLeft, hexpImpl]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let finiteIndexInProof_67 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (inlStrictBound_2 (fun l => (∑ a, x a • v a) (some l)),
      minToNat (2 * R) (x ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ none)))
  have hNatDegreeEqHcount : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have hPowEqPowLePowRight_68 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast algebraMapInProof_148) mulIdentity_8
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', hNeInProof, hcol, hbdImpl, differentiableOnEqExp⟩ :=
      numInProof_5 s {o // aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) ≠ 0}
      (fun o => aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o.1))
      (fun o => filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o.1)) (2 * J) M ρ
      (C * N) finiteIndexInProof_67 (fun o => o.2) hM hfr hNatDegreeEqHcount
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have indepInProof_42 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hPolynomialGtAlgebraMap : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact hNeInProof (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have pairInProof_27 : inlStrictBound_2 (fun l => X₁ (some l)) = inlStrictBound_2 (fun l => X₂ (some l)) ∧
      minToNat (2 * R) (x ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ none)) =
        minToNat (2 * R) (x' ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have distInProof_16 : ∀ P, (x - x') ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v P =
      filterInProof_3 (elimInProof_77 (2 ^ n) y) W P / aeval (elimInProof_77 (2 ^ n) y) P :=
    fun P => filterAevalEqFilter _ _ (x - x') P
  have hSMemR : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) ≠ 0 →
      |x ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o)| ≤ R ∧
      |x' ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o)| ≤ R := by
    intro o ho
    have h := hbdImpl ⟨o, ho⟩
    exact ⟨h.1.trans hSMemR, h.2.trans hSMemR⟩
  have hAevalDistinct_36 : ∀ o, aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) ≠ 0 →
      |filterInProof_3 (elimInProof_77 (2 ^ n) y) X₁ (mvPolynomialInProof_765 ξ o)| ≤
          R * |aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o)| ∧
      |filterInProof_3 (elimInProof_77 (2 ^ n) y) X₂ (mvPolynomialInProof_765 ξ o)| ≤
          R * |aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [filterAevalEqFilter, filterAevalEqFilter, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have hFinrankIdentity_3 : ∀ o, aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => differentiableOnEqExp ⟨o, ho⟩ q hq
  have hzeroImpl : ∀ o, aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o))| < 1 →
      (x - x') ⬝ᵥ filterAeval (elimInProof_77 (2 ^ n) y) v (mvPolynomialInProof_765 ξ o) = 0 := by
    intro o hvImpl finsuppSingle_53
    have ho : aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ o) ≠ 0 := by rw [hvImpl]; positivity
    have := xEqZero_46 (fun q hq =>
        padicNormLeOne_12 hq hvImpl (hFinrankIdentity_3 o ho q hq)) finsuppSingle_53
    linarith
  have hToExtEqBy : W none = 0 := by
    have onePosFinrank : aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ none) ≠ 0 := by
      rw [aevalEqU_2]; positivity
    have hb := hbd' none onePosFinrank
    have aevalInProof_80 := CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.boundAbsLe (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val pairInProof_27.2)
    have h0 := hzeroImpl none (aevalEqU_2 _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [distInProof_16, filterIdentity_59, aevalEqU_2] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have hSubIdentity_61 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [indepInProof_42]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → filterInProof_3 y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (elimInProof_77 (2 ^ n) y)
        (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [aevalIdentity_473, h0, zero_add]
    have hb := hAevalDistinct_36 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, filterIdentity_56, filterIdentity_56, abs_one, mul_one] at hb
    have hD2Impl : |filterInProof_3 y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [hSubIdentity_61, filterIdentity_27]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (elimInProof_77 (2 ^ n) y) (mvPolynomialInProof_765 ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [aevalIdentity_702, h0, zero_add]
    have hz := hzeroImpl _ hvu (by
      rw [distInProof_16, hvu, filterIdentity_46, hToExtEqBy, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|filterInProof_3 y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |filterInProof_3 y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [distInProof_16, hvu, filterIdentity_46, hToExtEqBy, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [indepInProof_42]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, pairInProof_27.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply hPolynomialGtAlgebraMap
    funext o
    rcases o with _ | l
    · exact hToExtEqBy
    · have hl := congrFun h l
      show W (some l) = 0
      rw [indepInProof_42, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have hvImpl := aevalIdentity_655 (2 ^ n) y ξ i
      have h := hFinrankIdentity_3 (some (Sum.inl i)) (by rw [hvImpl]; exact h0) q hq
      rw [distInProof_16, hvImpl, filterIdentity_47] at h
      rw [show filterInProof_3 y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (filterInProof_3 y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have hvImpl := aevalIdentity_655 (2 ^ n) y ξ i
    have hb := hAevalDistinct_36 (some (Sum.inl i)) (by rw [hvImpl]; exact hi)
    rw [hvImpl, filterIdentity_47, filterIdentity_47] at hb
    exact hb

end ExplicitBounds.CountingFieldsBounds.TowerConstants

end
