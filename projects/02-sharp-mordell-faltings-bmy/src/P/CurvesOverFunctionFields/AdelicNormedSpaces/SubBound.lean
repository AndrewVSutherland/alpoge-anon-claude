import P.CurvesOverFunctionFields.AdelicNormedSpaces.SumIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : GenElimCondition L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem sumGt_23 (hM : BothOffVData L t) {j : V ≃+ V'} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0}
    {e : Fin r → V} (htwImpl : ValuationFilterCondition_2 N σ j ν ν' e) {b : FieldPointAbsoluteValueStrictData L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (appendInProof_8 : UnivSupCondition b.1 (ν b) fun i => ∑ l, H i l • e l) :
    UnivSupCondition b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htwImpl.heightConjectureIffRoot, AlgEquiv.apply_symm_apply]
  rw [hj, htwImpl.conj b b' hb', AlgOfSizeQuotOfSizeCondition.fieldIdentity htwImpl.mvPolynomialDistinct hH γ b b' hγ, appendInProof_8]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem algebraMapMembership_43 (N : GenElimCondition L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem expIdentity_134 (hM : BothOffVData L t) {b : FieldPointAbsoluteValueStrictData L t} {w : Ω} (hw : logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.mvPolynomialIdentity N) := by
  have hpos := (hM.valuationIdentity_2 N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, valueEqZero_57] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have differentiableOnEqExp : Real.log (b.1 w) = -b.mvPolynomialIdentity N := by
    unfold logLeNatAbs at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← differentiableOnEqExp, Real.exp_log hp]

theorem subBound_35 (hM : BothOffVData L t) {b : FieldPointAbsoluteValueStrictData L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have hAddBound_26 : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (algebraMapMembership_43 N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hAddBound_26]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨hPosIffNeZeroIdentity, -, -⟩ := expIdentity_134 hM hw
    obtain ⟨hunit, -, hmult⟩ := hM.valuationIdentity_2 N b
    obtain ⟨n, hn⟩ := hmult _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.mvPolynomialIdentity N := by
        rw [← hn]
        unfold logLeNatAbs
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : logLeNatAbs (b.1 w) ≤ logLeNatAbs (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast hPosIffNeZeroIdentity)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory
