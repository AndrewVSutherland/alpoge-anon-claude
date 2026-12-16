module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module AbcStatement Arithmetic.V.EffectiveForm FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem monoInProof_30 {g g' : ℕ} {f : FormMvPolynomialHomogeneousFormData F d} (h : FormCondition_2 g f)
    (hg : g ≤ g') : FormCondition_2 g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem finCasesHeightEq (x : Fin 2 → F) : ht (natDegreeLtDerivative x) = heightLogHeight_5 x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, heightLogHeight_5, natDegreeLtDerivative, Height.logHeight₁_div_eq_logHeight, hx]

private theorem supportedConditionIff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : SupportedCondition v β (c • x) ↔ SupportedCondition v β x := by
  simp only [SupportedCondition, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem iffSmulApplySmulEqMul {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : SupportedConditionValuationCondition v β (c • x) ↔ SupportedConditionValuationCondition v β x := by
  simp only [SupportedConditionValuationCondition, supportedConditionIff hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem logIdealBound_12 {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    heightOneSpectrumValuation_14 P a ≤ logIdeal_2 U := by
  rw [heightOneSpectrumValuation_14, logIdeal_2]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v hvImpl => hU v hvImpl.1 hvImpl.2.1 hvImpl.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem powLeLog_31 {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem addLtPow {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := powLeLog_31 (show 4 ≤ k by omega)
  nlinarith

private theorem finrankBound_8 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.powBoundInProof_7 g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.add_memInProof (hG.mulLeMax (le_trans (by norm_num) h₂) (hG.bLePow 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.powBoundInProof_4 h₄
  have h₆ := hG.powBoundInProof_4 h₅
  set M := G^[6] g with hM
  have hGLeM : g ≤ M := hG.bLePow 6 g
  have hValueNonneg_31 : G g ≤ M := hG.up (hG.powBoundInProof_4 (i := 0) le_rfl) (by norm_num)
  have hAddIdentity_205 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have hAddIdentity_335 : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have hbig : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.derivIdealSheafIterate_pow_le le_rfl (le_trans (by norm_num) hbig)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have hprodImpl := Nat.mul_le_mul (Nat.add_le_add_right hAddIdentity_335 1) hAddIdentity_335
  nlinarith [Nat.mul_le_mul_right (M * M) hbig, Nat.mul_le_mul_right M hbig]

theorem cardPos_8 : LiftNumberFieldCondition_3 := by
  intro G G' hL nhdsInProof numInProof_6 hCoeffInProof_8 hSLImpl hSubmoduleHAIdentity hLP hSchemeEqO g F _ _ hF valuationInProof_108 d f α β hd hf hβ hα0 hfin mkRep
    n hn
  classical
  obtain ⟨i, hi, s, hs, hhit⟩ := hCoeffInProof_8 F d f β hd mkRep
  obtain ⟨P, Q, hsP, hlev, hPQ, hcop⟩ := hSLImpl F d f β i s (Finset.card_pos.1 (by omega)) hhit
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : FormCondition_2 (8 * g + 12) f := monoInProof_30 hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, hlevel⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig hlev
  obtain ⟨S₂, hS₂, hValuation_17⟩ := hSchemeEqO (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig hlev.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have hFieldTermLeMul := finrankBound_8 hL g
  rw [← hE] at hFieldTermLeMul
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have hNCImpl : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast addLtPow hNCImpl
  obtain ⟨hsum, hValueNonneg_35⟩ := hSubmoduleHAIdentity g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, hTvImpl⟩ := numInProof_6 F (f.existsSubmoduleAnalyticAt α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.existsSubmoduleAnalyticAt α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, natDegreeLtDerivative x = a := ⟨_, rfl⟩
  have hxa : heightLogHeight_5 x = ht a := by rw [← ha, finCasesHeightEq]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ hValueNonneg_35 (by omega)
  have distInProof_12 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have idealSpan_49 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, natDegreeLtDerivative, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have oneLeExpExp := nhdsInProof F F P P.natDegree (G (8 * g + 12)) a hlev.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have hdegImpl : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have hcountImpl : 2 * ht a - G (G (8 * g + 12)) ≤ heightOneSpectrumValuation_14 P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.valuationStrictBound_2 (8 * g + 12)).le
    have h₁ := (valuationInProof_108 (G (8 * g + 12)) P hg₂ hPb hlev.2.1 a hPa).2
    have hdegImpl : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [valueNonneg_2 a]
  obtain ⟨v, ⟨hva, mvPolynomialInProof_37, hMvPolynomialHeightOneSpectrum_2⟩, hvImpl⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := logIdealBound_12 (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := logIdealBound (S₁ ∪ S₂) T
    have hw₂ := logIdealBound S₁ S₂
    have hHC : ht β + 1 ≤ g + 1 := by linarith
    have hMulMemO := mul_le_mul_of_nonneg_left hHC hN₀
    have intermediateFieldInProof_132 : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at hvImpl
  obtain ⟨⟨hv₁, hv₂⟩, hvT⟩ := hvImpl
  have hxs (s : ℕ) : f.existsSubmoduleAnalyticAt α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, natDegreeLtDerivative, mul_div_cancel₀ _ hx₁]
    rw [← powIdentity_187, hsx, ← hx, existsSubmoduleAnalyticAt, existsSubmoduleAnalyticAt, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have rangeInProof_117 : SupportedConditionValuationCondition v β (f.existsSubmoduleAnalyticAt α (N + i)) := by
    rw [hxs, iffSmulApplySmulEqMul (hc i)]
    exact hValuation_17 v hv₂ a hva mvPolynomialInProof_37 hMvPolynomialHeightOneSpectrum_2
  refine ⟨v, ⟨rangeInProof_117.1, fun m hm hNeInProof => ?_⟩, rangeInProof_117⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact hTvImpl v hvT m hmN hNeInProof
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, supportedConditionIff (hc s)]
    exact (hlevel v hv₁ a hva mvPolynomialInProof_37).2 s (by omega)

end Corollaries.EffectiveNumberFieldBounds
