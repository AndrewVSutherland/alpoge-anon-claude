module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open AbcStatement Real Module NumberField
open scoped Classical

private lemma logBound_552 {z w : ℂ} (hzw : w * 108 ^ 3 = z ^ 3) :
    Real.log (1 + ‖z‖) ≤ 5 + Real.log (max 1 ‖w‖) / 3 := by
  have hn : ‖w‖ * 108 ^ 3 = ‖z‖ ^ 3 := by
    have := congrArg norm hzw
    simpa [norm_mul, norm_pow] using this
  have hz0Impl := norm_nonneg z
  set m := max 1 (‖z‖ / 108) with hm
  have h1 : 1 + ‖z‖ ≤ 109 * m := by
    have ha : 1 ≤ m := le_max_left _ _
    have hb : ‖z‖ / 108 ≤ m := le_max_right _ _
    rcases le_total ‖z‖ 108 with h | h
    · linarith
    · linarith
  have h3 : m ^ 3 = max 1 ‖w‖ := by
    rcases le_total ‖z‖ 108 with h | h
    · have hm' : m = 1 := max_eq_left (by rw [div_le_one (by norm_num)]; exact h)
      have hw : ‖w‖ ≤ 1 := by
        have : ‖z‖ ^ 3 ≤ 108 ^ 3 := pow_le_pow_left₀ hz0Impl h 3
        nlinarith
      rw [hm', max_eq_left hw]
      norm_num
    · have hm' : m = ‖z‖ / 108 := max_eq_right (by rw [one_le_div (by norm_num)]; exact h)
      have hw : 1 ≤ ‖w‖ := by
        have : (108 : ℝ) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
        nlinarith
      rw [hm', max_eq_right hw, div_pow, ← hn]
      field_simp
  have hmpos : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have differentiableOnEqExp : Real.log (1 + ‖z‖) ≤ Real.log 109 + Real.log m := by
    rw [← Real.log_mul (by norm_num) hmpos.ne']
    exact Real.log_le_log (by positivity) h1
  have hlm : Real.log m = Real.log (max 1 ‖w‖) / 3 := by
    rw [← h3, Real.log_pow]
    push_cast
    ring
  have hLogEqBy_92 : Real.log 109 ≤ 5 := by
    have hLogEqLogLeLog_8 : Real.log 109 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hLogEqLogLeLog_8
    have := Real.log_two_lt_d9
    push_cast at hLogEqLogLeLog_8
    linarith
  linarith

private lemma mvPolynomialEqSupport_39 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (MvPolynomial.rename f Q).support, |((MvPolynomial.rename f Q).coeff m : ℝ)| =
      ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| := by
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro x _ y _ hxy
    exact Finsupp.mapDomain_injective hf hxy

private lemma totalDegreeLeMvPolynomial_4 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ (MvPolynomial.rename f Q).totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f Q).support := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have := MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this


private lemma heightEqFinrank_5 {F : Type} [Field F] [NumberField F] (x : F) :
    Height.logHeight₁ x = finrank ℚ F * ht x := by
  have : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht]
  field_simp

private lemma logLeFinrank_26 (supportRenameOfInjective : IntermediateFieldAlgebraicCondition_4) (hEval : NumberFieldMvPolynomialCondition_92)
    (supportRenameOfInjective_2 : NumberFieldInfinitePlaceCondition_16) (hVal : PrimeIntermediateFieldCondition_6) (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hp : 3 ≤ p) (hMem_20 : AlgebraicZModCondition L j Λ A)
    (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L)
    (hvalImpl : ∀ i, val i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      val i = Λ.weierstrassP (elimCexp_2 Λ h a) ∨
        val i = Λ.derivWeierstrassP (elimCexp_2 Λ h a))
    (hγ : ((γ : AlgebraicImpl) : ℂ) = MvPolynomial.aeval val P) (hValueNonneg_24 : γ ≠ 0) :
    -Real.log ‖((γ : AlgebraicImpl) : ℂ)‖ ≤
      finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * (finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3)) := by
  obtain ⟨M, _, c, β, hlocMon, hc, hβ, hinf, hfin⟩ := hVal p L j Λ A hp hMem_20
  choose b hBEqMul hMvPolynomial using fun i => hβ (val i) (hvalImpl i)
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let _ : Algebra L M := (IntermediateField.inclusion hlocMon).toRingHom.toAlgebra
  let φ : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hφ : Function.Injective φ := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let α : s → M := fun i => b i
  have hγ' : MvPolynomial.aeval α Q = algebraMap L M γ := by
    apply hφ
    rw [show φ (algebraMap L M γ) = ((γ : AlgebraicImpl) : ℂ) from rfl, hγ, MvPolynomial.aeval_rename,
      MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (φ.comp (algebraMap ℤ M)) (algebraMap ℤ ℂ)]
    exact congrArg (fun f => MvPolynomial.eval₂Hom (algebraMap ℤ ℂ) f Q) (funext fun i => hMvPolynomial i)
  have hc3 : c ^ 3 = algebraMap L M j := by
    apply hφ
    rw [map_pow, show φ (algebraMap L M j) = ((j : AlgebraicImpl) : ℂ) from rfl,
      show φ c = ((c : AlgebraicImpl) : ℂ) from rfl, hc]
    have hj := hMem_20.2.1
    field_simp
    linear_combination -hj
  have hMulBound_28 : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hCLeH : Height.logHeight₁ c = finrank ℚ M * ht j / 3 := by
    have := Height.logHeight₁_pow c 3
    rw [hc3, heightEqFinrank_5, algebraMapIdentity_10] at this
    push_cast at this
    linarith
  have hE := hEval M s α Q
  have hPl := supportRenameOfInjective_2 M s α c (2 * p) (10 ^ 16) (by omega) (by norm_num)
    (fun v i => by have := hinf (b i) (hBEqMul i) v; push_cast; exact this)
    (fun v i => hfin (b i) (hBEqMul i) v)
  rw [hγ', heightEqFinrank_5, algebraMapIdentity_10] at hE
  push_cast at hPl
  have expInProof_148 : Real.log (10 ^ 16 : ℝ) ≤ 45 := by
    have h1 : Real.log (10 ^ 16 : ℝ) ≤ 64 * Real.log 2 := by
      calc Real.log (10 ^ 16 : ℝ) ≤ Real.log (2 ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hFinrankIdentity : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h2p : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by norm_cast; omega)
  set K := 45 + 6 * Real.log (2 * p) + 2 * ht j / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : Height.logHeight (fun i : Option s => i.elim 1 α) ≤ finrank ℚ M * K := by
    rw [hCLeH] at hPl
    have hexpImpl : (finrank ℚ M : ℝ) * K = finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
        2 * (finrank ℚ M * ht j / 3) := by
      rw [hK]
      ring
    calc _ ≤ finrank ℚ M * (Real.log (10 ^ 16) + 6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := hPl
      _ = finrank ℚ M * Real.log (10 ^ 16) + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by ring
      _ ≤ finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by
            gcongr
      _ = _ := hexpImpl.symm
  have hDegreeOfIdentity : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  have hEImpl : (finrank ℚ M : ℝ) * ht γ ≤ finrank ℚ M *
      (Real.log (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) + Q.totalDegree * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hα hDegreeOfIdentity]
  have hLeOfMulLeMulLeftIdentity_2 := le_of_mul_le_mul_left hEImpl hMulBound_28
  have naturalInProof_45 : ((γ : AlgebraicImpl) : ℂ) ≠ 0 := fun h0 => hValueNonneg_24 (Subtype.ext (Subtype.ext h0))
  have hinv := supportRenameOfInjective L γ⁻¹
  rw [← heightEqFinrank_5, Height.logHeight₁_inv, heightEqFinrank_5] at hinv
  have hcoe : (((γ⁻¹ : L) : AlgebraicImpl) : ℂ) = (((γ : L) : AlgebraicImpl) : ℂ)⁻¹ := by
    push_cast
    rfl
  rw [hcoe, norm_inv] at hinv
  have hlowImpl : -Real.log ‖((γ : AlgebraicImpl) : ℂ)‖ ≤ finrank ℚ L * ht γ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr naturalInProof_45)) (le_max_right _ _)).trans hinv
  rw [mvPolynomialEqSupport_39 Subtype.val_injective]
  have hdegImpl : (Q.totalDegree : ℝ) ≤ (MvPolynomial.rename Subtype.val Q).totalDegree := by
    exact_mod_cast totalDegreeLeMvPolynomial_4 Subtype.val_injective Q
  nlinarith [mul_le_mul_of_nonneg_left hLeOfMulLeMulLeftIdentity_2 hd.le, mul_le_mul_of_nonneg_right hdegImpl
    (mul_nonneg hd.le hK0)]

theorem hEvalCardCondition : CorollariesCondition_177 := by
  intro supportRenameOfInjective hEval supportRenameOfInjective_2 hVal cardCondition p _ L _ j Λ A l hp hred hMem_20 hl
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.mpr Module.finrank_pos
  have hFinrankIdentity : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hLogEqLogNonneg_2 : 0 ≤ Real.log p := Real.log_nonneg (by norm_cast; omega)
  have hDenLeH : 0 ≤ (finrank ℚ L : ℝ) * ht j := mul_nonneg (by linarith) hFinrankIdentity
  have hdpImpl : 0 ≤ (finrank ℚ L : ℝ) * Real.log p := mul_nonneg (by linarith) hLogEqLogNonneg_2
  rw [evalIff] at hl
  have hG : Real.log (1 + ‖Λ.g₂‖) ≤ 5 + finrank ℚ L * ht j / 3 := by
    have h1 := logBound_552 hMem_20.2.1
    have h2 := supportRenameOfInjective L j
    linarith
  obtain ⟨hs1, hs2Impl⟩ := cardCondition Λ hred hMem_20.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < 1 + ‖Λ.g₂‖ := by positivity
    have memComplSingletonIff : Real.log 20 ≤ 4 := by
      have h1 : Real.log 20 ≤ 5 * Real.log 2 := by
        calc Real.log 20 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    calc ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := hs2Impl
      _ = Real.exp (Real.log 20 + Real.log (1 + ‖Λ.g₂‖) / 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]
        ring_nf
      _ ≤ Real.exp (l / 100) := Real.exp_le_exp.mpr (by nlinarith)
  · intro ι P val γ hvalImpl hγ hValueNonneg_24
    have h := logLeFinrank_26 supportRenameOfInjective hEval supportRenameOfInjective_2 hVal p L j Λ A hp hMem_20 ι P val γ hvalImpl hγ hValueNonneg_24
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hLogIdentity_3 : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0
    have h2 := Real.log_two_lt_d9
    have hK : finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3) ≤ l / 10 := by
      rw [hLogIdentity_3, hl]
      nlinarith
    have hdegImpl : (0 : ℝ) ≤ P.totalDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK hdegImpl]

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
