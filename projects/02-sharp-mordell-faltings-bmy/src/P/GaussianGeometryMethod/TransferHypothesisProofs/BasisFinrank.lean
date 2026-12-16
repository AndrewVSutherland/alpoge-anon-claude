import P.NumberFieldHouses.RestrictionOfScalars.CardLePow

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl.NumberFieldCondition_7

variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_48 : 0 ≤ cfInProof F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem valueEqZero_330 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [varLocalHeight, h]

private theorem valueEqZero_390 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [varLocalHeight, h]

private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem logBound_76 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    varLocalHeight a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem emptyIdentity_7 {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem basisFinrank_2 : TypConditionCondition := by
  intro hR hcomapEq hENNRealBound reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, hNormLeD, hValueNonneg, hMinLeRightIdentity⟩ := differentIdealNeHouse (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with hPeriodPairIdentity_2
  have hValueNonneg_26 : Δ ≠ 0 := pow_ne_zero _ hValueNonneg
  have hMulEqHcomapEq : ∀ t : 𝓞 F, RedBaseCondition n (Δ * t) := fun t => hcomapEq F n δ t hNormLeD
  obtain ⟨k, β, factorialInProof_2, hFactorialClogIdentity, formHeightInProof_10, hCStrictBound⟩ := clogIdentity hR reduced n hValueNonneg_26 hMulEqHcomapEq
  set d := finrank ℚ F with hdd
  set l := cfInProof F with hl
  have hAlgebraMapNeZero : 0 ≤ l := valueNonneg_48
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with hLogIdentity_4
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ hd1Impl
  have expInProof_149 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp hAlgebraMapNeZero
  have hExpIdentity_93 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) expInProof_149
  have hG1Impl : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * finrankExp F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ hd1Impl (by omega)
    calc 16 * (d : ℝ) * finrankExp F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [finrankExp]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨coeffEqSign, hbf, hHframe_3⟩ := hENNRealBound F Δ G hValueNonneg_26 hframe
  have hRem : ∀ i, RedBaseCondition n (coeffEqSign i) := fun i => by
    obtain ⟨t, ht⟩ := hHframe_3 i
    rw [ht]
    exact hMulEqHcomapEq t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := emptyIdentity_7 (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := factorialInProof_2
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim coeffEqSign β) with hm
  have hRem_2 : RedBaseCondition n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have hflat0 : RedBaseCondition n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have hByIdentity_570 : ∀ o, RedBaseCondition n (m o) := by
    rintro (_ | i | j)
    · exact hRem_2
    · exact hRem i
    · exact hFactorialClogIdentity j
  have hByIdentity_511 : ∀ o, varLocalHeight (m o) ≤ x := by
    rintro (_ | i | j)
    · exact valueEqZero_330.trans_le hx0
    · exact logBound_76 (by linarith) (hbf.1 i)
    · refine logBound_76 (by linarith) ((formHeightInProof_10 j).trans ?_)
      have hKBound : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast factorialInProof_2) _).trans
          (pow_le_pow_right₀ hd1Impl (by have := Nat.clog_mono_right 2 factorialInProof_2; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul hKBound (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have hLogBound_65 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Impl) (Real.one_le_exp (by linarith))
      linarith
    have hAlgebraMapEqAeval_3 : house (δ : F) ≤ B := hMinLeRightIdentity.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have hHouseEqBy_8 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [hPeriodPairIdentity_2]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) hAlgebraMapEqAeval_3 _)
    have independentInProof_2 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) hHouseEqBy_8
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) independentInProof_2
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, clogLeMul d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hByIdentity_570 o
    · rw [Function.extend_apply' _ _ _ h]
      exact hflat0
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hByIdentity_511 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact hx0
  · have := cardLePow (d := d) hd hn hAlgebraMapNeZero expInProof_149 hLogBound_65
    simpa [logFinrank_4] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + logFinrank_5 F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, hrem⟩ := finrankBound_62 hG1Impl hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * coeffEqSign i with remInProof_5
    have hRemEqSum : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (coeffEqSign i : F) := by
      rw [remInProof_5]
      push_cast
      rfl
    have hRemEqBy : RedBaseCondition n rem := by
      have hyL : y ∈ submoduleInProof_368 hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * coeffEqSign i ∈ submoduleInProof_368 hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show coeffEqSign i ∈ submoduleInProof_368 hR n from hRem i)
      exact (submoduleInProof_368 hR n).sub_mem hyL hs
    have hHouseIdentity_5 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := hRemEqSum ▸ hrem
    obtain ⟨c', hc', hNormEqBy_2⟩ := hCStrictBound rem hRemEqBy
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * coeffEqSign i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', remInProof_5]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (addLeExp_4 hd hG1Impl hxz
            ((houseLeExp y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (hNormEqBy_2 j).trans (clogLeExp_3 hd factorialInProof_2 hG1Impl hxz (house_nonneg _) hHouseIdentity_5)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
