module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

namespace ArithmeticVariantsCondition_82

private lemma valuationLeOne_3 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuationEqOne_150 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have h6Impl := valuationLeOne_3 v 6
  have hp := valuationLeOne_3 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' h6Impl le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma valuationEqOne_162 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have h6Impl := valuationLeOne_3 v 6
  have hp := valuationLeOne_3 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using h6Impl) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma valuationEqOne_170 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvImpl : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← hvImpl, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def discrInProof (m : ℕ) : ℕ := 2 ^ m

private lemma powLePowRightLe_2 (m : ℕ) (h : 5 ≤ m) : 20 ≤ discrInProof m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma pBound_11 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 20 ≤ p :=
  (powLePowRightLe_2 (2 ^ 160) (by norm_num)).trans hp

private lemma vAddEqZero_7 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : vAdd v x = 0 := by
  simp [vAdd, h]

end ArithmeticVariantsCondition_82

open ArithmeticVariantsCondition_82 in
theorem inlInProof_35 : ArithmeticVariantsCondition_82 := by
  intro hdescInProof_27 hOrdNonneg hconstInProof_3 hAlg wittVector_117 hunitInProof_6 dvdRefl hNO F _ _ W p hΔ hp hFieldTermLeMul hdegImpl hN
  have := Fact.mk hp
  have memComplSingletonIff : 20 ≤ p := pBound_11 hFieldTermLeMul
  obtain ⟨valuationWithZero_4, hdivImpl⟩ := hNO F W p hΔ hp memComplSingletonIff hN
  rcases dvdRefl F W p hΔ hp hFieldTermLeMul hdegImpl hN with finsuppSingle_53 | hvalImpl
  · exact Or.inl finsuppSingle_53
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have hPowEqLeSelfPow_5 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have hInstFintypeNeZero : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ vAdd v (jInv W) → (3 : ℤ) ∣ vAdd v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨hPowEqLeSelfPow_5 h2, fun v hvImpl hj => hdivImpl (by omega) v (by simpa using hvImpl) hj⟩
  refine hunitInProof_6 F W p k hΔ (by omega) hInstFintypeNeZero valuationWithZero_4 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, hlowImpl, hupImpl⟩ := hvalImpl
  set j := algebraMap F L (jInv W) with hJInvEqPow
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with hDerivativeIdentity_4
  have hBaseChangeEqAlgebraMap : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hBaseChangeEqAlgebraMap)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w hvImpl h6Impl => hconstInProof_3 F L p hcyc v w hvImpl (valuationEqOne_150 v p h6Impl)
  have hjL : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [hJInvEqPow, jInv, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have hordImpl : ∀ w, 3 * min 0 (vAdd w j) - 144 * vAdd w (p : L) +
      (valuationVAdd (6 * p) k j w : ℤ) ≤ vAdd w φ := by
    intro w
    by_cases hg : valuationVAdd (6 * p) k j w = 0
    · simpa [hg] using hlowImpl w
    unfold valuationVAdd at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨valuationInProof_87, hj0⟩ := hc
      have hAevalEqPow : vAdd w (p : L) = 0 := vAddEqZero_7 w _ (valuationEqOne_150 w p valuationInProof_87)
      have hminImpl : min 0 (vAdd w j) = 0 := min_eq_left hj0
      have hConstantCoeffEqZero : 0 ≤ vAdd w φ := by simpa [hminImpl, hAevalEqPow] using hlowImpl w
      have complexInProof_8 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ vAdd w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨hPowEqLeSelfPow_5 h2, ?_⟩
        obtain ⟨v, hvImpl⟩ := (hAlg F L).1 w
        have hValuationIdentity_55 : v.valuation F ((6 * p : ℕ) : F) = 1 := valuationEqOne_170 v w hvImpl _ valuationInProof_87
        have he := hunr v w hvImpl hValuationIdentity_55
        have hOneBound_32 : 0 ≤ vAdd v (jInv W) := by
          have := (hAlg F L).2 v w (jInv W) hvImpl
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have hAevalIdentity_24 := (hAlg F L).2 v w W.Δ hvImpl
        rw [he, Nat.cast_one, one_mul] at hAevalIdentity_24
        rw [hAevalIdentity_24]
        exact hdivImpl (by omega) v (by simpa using hValuationIdentity_55) hOneBound_32
      have := hOrdNonneg L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel hBaseChangeEqAlgebraMap hy
        (valuationEqOne_162 w p valuationInProof_87) (hjL ▸ hj0) complexInProof_8 hConstantCoeffEqZero
      rw [hminImpl, hAevalEqPow, hjL]
      simpa using this
    · simp at hg
  have hSumMemPowerset := hdescInProof_27 L φ j p (valuationVAdd (6 * p) k j) hφ (by omega) hordImpl hupImpl
  have hdesc := wittVector_117 F L (jInv W) (6 * p) k hunr
  rw [hJInvEqPow, algebraMapIdentity_10] at hSumMemPowerset
  exact le_trans hdesc hSumMemPowerset

end Arithmetic.Variants.ModularFormHeights
