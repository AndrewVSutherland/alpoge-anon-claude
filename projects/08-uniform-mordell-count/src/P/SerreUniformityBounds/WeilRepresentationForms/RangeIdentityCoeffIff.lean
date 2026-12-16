import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

noncomputable section

namespace Corollaries

open ModularForm ModularFormClass EisensteinSeries PowerSeries UpperHalfPlane ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma

private lemma addDivisibility_3 (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have hres : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact hres d)

private def powerSeries_41 (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

private def powerSeries_45 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

private def powerSeries_48 : PowerSeries ℤ :=
  powerSeries_45 + 100 * powerSeries_41 3 ^ 2 + 8000 * powerSeries_41 3 ^ 3 - 147 * powerSeries_41 5 ^ 2

private lemma powerSeriesIdentity_46 :
    12 * powerSeries_45 = 5 * powerSeries_41 3 + 7 * powerSeries_41 5 := by
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, map_add, powerSeries_45, powerSeries_41, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (addDivisibility_3 n)

private lemma powerSeriesIdentity_73 :
    (1 + 240 * powerSeries_41 3) ^ 3 - (1 - 504 * powerSeries_41 5) ^ 2 = 1728 * powerSeries_48 := by
  unfold powerSeries_48
  linear_combination -144 * powerSeriesIdentity_46

private lemma qExpansionEqPowerSeries :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * powerSeries_41 3) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSeries_41, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    simp [powerSeries_41, hn.ne', hb, map_ofNat]
    norm_num

private lemma qExpansionEqPowerSeries_2 :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * powerSeries_41 5) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSeries_41, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    simp [powerSeries_41, hn.ne', hb, map_ofNat]
    norm_num

private def modularFormInProof_5 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma qExpansionIdentity_2 :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) powerSeries_48 := by
  have hfunImpl : (ModularForm.discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑modularFormInProof_5 := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [modularFormInProof_5, sub_apply, coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have toIntegerInProof : qExpansion 1 modularFormInProof_5 = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [modularFormInProof_5, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℂ)) powerSeriesIdentity_73
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hint
  rw [hfunImpl, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, toIntegerInProof, qExpansionEqPowerSeries,
    qExpansionEqPowerSeries_2]
  simp only [map_sub, map_mul, map_ofNat, map_add, map_one] at hint ⊢
  rw [hint, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat (PowerSeries.C (R := ℂ)) 1728,
    ← map_mul]
  norm_num

private def subringMvPolynomial_5 (A : Subring ℂ) : Subring (PowerSeries ℂ) :=
  (PowerSeries.map A.subtype).range

private lemma coeffIff_23 {A : Subring ℂ} {p : PowerSeries ℂ} :
    p ∈ subringMvPolynomial_5 A ↔ ∀ i, p.coeff i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩ i
    simp
  · intro hp
    refine ⟨PowerSeries.mk fun i => ⟨p.coeff i, hp i⟩, ?_⟩
    ext i
    simp

private lemma powerSeriesMembership_11 (A : Subring ℂ) (s : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) s ∈ subringMvPolynomial_5 A :=
  coeffIff_23.2 fun i => by simp [intCast_mem]

private def powerSeries_58 : PowerSeries ℂ :=
  PowerSeries.mk fun n => (qExpansion 1 ModularForm.discriminant).coeff (n + 1)

private lemma powerSeriesEqQExpansion :
    PowerSeries.X * powerSeries_58 = qExpansion 1 ModularForm.discriminant := by
  ext n
  rcases n with _ | n
  · simpa [powerSeries_58] using (PowerSeries.coeff_of_lt_order 0
      (by rw [discriminant_qExpansion_order]; exact zero_lt_one)).symm
  · simp [powerSeries_58, PowerSeries.coeff_succ_X_mul]

private lemma powerSeriesEqOne_6 (A : Subring ℂ) :
    ∃ V ∈ subringMvPolynomial_5 A, V * powerSeries_58 = 1 := by
  have hmem : powerSeries_58 ∈ subringMvPolynomial_5 A := by
    refine coeffIff_23.2 fun i => ?_
    rw [powerSeries_58, PowerSeries.coeff_mk]
    exact coeffIff_23.1 (qExpansionIdentity_2 ▸ powerSeriesMembership_11 A _) (i + 1)
  obtain ⟨U, hU⟩ := hmem
  have hconst : PowerSeries.constantCoeff U = ((1 : Aˣ) : A) := by
    apply Subtype.ext
    have := congrArg (PowerSeries.coeff 0) hU
    simp only [PowerSeries.coeff_map, powerSeries_58, PowerSeries.coeff_mk, zero_add,
      discriminant_qExpansion_coeff_one] at this
    simpa using this
  refine ⟨PowerSeries.map A.subtype (PowerSeries.invOfUnit U 1), ⟨_, rfl⟩, ?_⟩
  rw [← hU, ← map_mul, mul_comm, PowerSeries.mul_invOfUnit U 1 hconst, map_one]

private lemma coeffIdentity_157 {V S : PowerSeries ℂ} {a : ℕ} (hV : PowerSeries.constantCoeff V = 1)
    (hS : ∀ j < a, S.coeff j = 0) :
    (∀ j < a, (V * S).coeff j = 0) ∧ (V * S).coeff a = S.coeff a := by
  obtain ⟨T, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := a)).2 hS
  rw [mul_left_comm]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ a ≤ j by omega]
  · simp [PowerSeries.coeff_X_pow_mul', hV]

private lemma qExpansionEqPowerSeries_3 {A : Subring ℂ} {k : ℕ}
    (g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (hg : qExpansion 1 g ∈ subringMvPolynomial_5 A) :
    ∃ h : ModularForm 𝒮ℒ (((12 * k : ℕ) : ℤ) - 12), qExpansion 1 h ∈ subringMvPolynomial_5 A ∧
      qExpansion 1 g - (qExpansion 1 g).coeff 0 • qExpansion 1 E₄ ^ (3 * k) =
        PowerSeries.X * (powerSeries_58 * qExpansion 1 h) ∧
      ∀ τ, g τ = (qExpansion 1 g).coeff 0 * E₄ τ ^ (3 * k) +
        ModularForm.discriminant τ * h τ := by
  set c := (qExpansion 1 g).coeff 0 with hc
  set E : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * k))
  set f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := g - c • E with hf
  have hfq : qExpansion 1 f = qExpansion 1 g - c • qExpansion 1 E₄ ^ (3 * k) := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [E, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hE0 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have rEqZero : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hfq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hE0, one_pow, smul_eq_mul, mul_one, hc, sub_self]
  set h := CuspForm.discriminantEquiv (toCuspForm f rEqZero)
  have hQExpansionEqPowerSeries_2 : qExpansion 1 f = PowerSeries.X * (powerSeries_58 * qExpansion 1 h) := by
    rw [qExpansion_eq_qExpansion_discriminant_mul f rEqZero, ← mul_assoc, powerSeriesEqQExpansion]
  have hfA : qExpansion 1 f ∈ subringMvPolynomial_5 A := by
    refine coeffIff_23.2 fun i => ?_
    rw [hfq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    refine sub_mem (coeffIff_23.1 hg i) (mul_mem (coeffIff_23.1 hg 0) ?_)
    exact coeffIff_23.1 (pow_mem (qExpansionEqPowerSeries ▸ powerSeriesMembership_11 A _) _) i
  have hSA : powerSeries_58 * qExpansion 1 h ∈ subringMvPolynomial_5 A := by
    refine coeffIff_23.2 fun i => ?_
    have := coeffIff_23.1 hfA (i + 1)
    rwa [hQExpansionEqPowerSeries_2, PowerSeries.coeff_succ_X_mul] at this
  obtain ⟨V, hAlgebraMapMemA, hV⟩ := powerSeriesEqOne_6 A
  refine ⟨h, ?_, hfq ▸ hQExpansionEqPowerSeries_2, fun τ => ?_⟩
  · have hh : qExpansion 1 h = V * (powerSeries_58 * qExpansion 1 h) := by
      rw [← mul_assoc, hV, one_mul]
    rw [hh]
    exact mul_mem hAlgebraMapMemA hSA
  · have hτ : ModularForm.discriminant τ * h τ = f τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm f rEqZero) τ
    have hfτ : f τ = g τ - c * E₄ τ ^ (3 * k) := by
      simp only [hf, E, sub_apply, _root_.smul_apply, coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, smul_eq_mul]
    linear_combination -hfτ - hτ

private lemma powerSeriesEqOne_7 :
    PowerSeries.constantCoeff powerSeries_58 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_58, PowerSeries.coeff_mk,
    zero_add, discriminant_qExpansion_coeff_one]

private lemma rangeIdentity_14 (A : Subring ℂ) (m : ℕ) :
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (a : ℕ), qExpansion 1 g ∈ subringMvPolynomial_5 A →
      (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧
        (∀ i < a, c i = 0) ∧ c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧
        ∀ τ, g τ = ∑ i ∈ Finset.range (m + 1),
          c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  induction m with
  | zero =>
    intro g a hg ha
    obtain ⟨h, -, hq, hτ⟩ := qExpansionEqPowerSeries_3 g hg
    have hzeroImpl : ⇑h = 0 := levelOne_neg_weight_eq_zero (by norm_num) h
    have hDegreeOfNeZero : ∀ i, i ≠ 0 → (qExpansion 1 g).coeff i = 0 := by
      intro i hi
      have := congrArg (PowerSeries.coeff i) hq
      simpa [hzeroImpl, qExpansion_zero, PowerSeries.coeff_one, hi] using this
    refine ⟨fun i => if i = 0 then (qExpansion 1 g).coeff 0 else 0, fun i => ?_, fun i hi => ?_, ?_,
      fun i hi => ?_, fun τ => ?_⟩
    · dsimp only
      split_ifs
      exacts [coeffIff_23.1 hg 0, zero_mem _]
    · dsimp only
      split_ifs with h0
      · subst h0
        exact ha 0 hi
      · rfl
    · dsimp only
      split_ifs with h0
      · rw [h0]
      · exact (hDegreeOfNeZero a h0).symm
    · simp [show i ≠ 0 by omega]
    · simp [hτ, hzeroImpl]
  | succ m ih =>
    intro g a hg ha
    obtain ⟨h, submoduleSubfield_5, hq, hτ⟩ := qExpansionEqPowerSeries_3 g hg
    have hlead : (∀ i < a - 1, (qExpansion 1 h).coeff i = 0) ∧
        (0 < a → (qExpansion 1 h).coeff (a - 1) = (qExpansion 1 g).coeff a) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h0 => absurd h0 (lt_irrefl 0)⟩
      obtain ⟨V, -, hV⟩ := powerSeriesEqOne_6 A
      have hV0 : PowerSeries.constantCoeff V = 1 := by
        have := congrArg PowerSeries.constantCoeff hV
        rwa [map_mul, powerSeriesEqOne_7, mul_one, map_one] at this
      have hshift : ∀ j, (powerSeries_58 * qExpansion 1 h).coeff j =
          (qExpansion 1 g).coeff (j + 1) := by
        intro j
        have := congrArg (PowerSeries.coeff (j + 1)) hq
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_smul, ha 0 ha0, zero_smul,
          sub_zero] at this
        exact this.symm
      have hmainImpl := coeffIdentity_157 hV0 (a := a - 1) fun j hj => by
        rw [hshift]
        exact ha (j + 1) (by omega)
      rw [← mul_assoc, hV, one_mul] at hmainImpl
      refine ⟨hmainImpl.1, fun _ => ?_⟩
      rw [hmainImpl.2, hshift, Nat.sub_add_cancel ha0]
    obtain ⟨c', hCNotMemAdjoin, hc0, hca, hcmImpl, hHasSumEqBy⟩ :=
      ih (ModularForm.mcast (by push_cast; ring) h) (a - 1) submoduleSubfield_5 hlead.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => if i = 0 then (qExpansion 1 g).coeff 0 else c' (i - 1) :=
      ⟨_, rfl⟩
    have hQExpansionIdentity_4 : c 0 = (qExpansion 1 g).coeff 0 := by simp [hc]
    have hcsucc : ∀ i, c (i + 1) = c' i := by simp [hc]
    refine ⟨c, fun i => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun τ => ?_⟩
    · rcases i with _ | i
      · rw [hQExpansionIdentity_4]
        exact coeffIff_23.1 hg 0
      · rw [hcsucc]
        exact hCNotMemAdjoin i
    · rcases i with _ | i
      · rw [hQExpansionIdentity_4]
        exact ha 0 hi
      · rw [hcsucc]
        exact hc0 i (by omega)
    · rcases a with _ | a
      · exact hQExpansionIdentity_4
      · have hlast := hlead.2 (Nat.succ_pos a)
        simp only [Nat.add_sub_cancel] at hca hlast
        rw [hcsucc, hca]
        exact hlast
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hcsucc]
      exact hcmImpl i (by omega)
    · have hh : h τ = _ := hHasSumEqBy τ
      rw [hτ, hh, Finset.mul_sum,
        Finset.sum_range_succ' (fun i => c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m + 1 - i)))]
      simp only [hcsucc, hQExpansionIdentity_4, Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeIdentityCoeffIff : SubringModularFormCondition := fun A m a g hA ha =>
  rangeIdentity_14 A m g a (coeffIff_23.2 hA) ha

end Corollaries
