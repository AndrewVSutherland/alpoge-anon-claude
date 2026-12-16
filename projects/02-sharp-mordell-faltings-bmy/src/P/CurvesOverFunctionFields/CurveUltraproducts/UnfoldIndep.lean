import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open Module FunctionFieldCurves Filter

namespace LinearIndependentEmptyTypeSmulDivTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem fEqAlgebraMap_4 (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k K] (X : Frame k K) {f : K}
    (hf : X.D f = 0) : ∃ c : k, f = algebraMap k K c := by
  by_contra h
  obtain ⟨D', hD'⟩ := hL.frameCondition k K f fun c hc => h ⟨c, hc⟩
  have h1 := congrArg (fun E : Derivation k K K => E X.x) (hL.derivationCondition k K D' X.D f hD')
  simp only [X.hD, hf, zero_smul, Derivation.zero_apply] at h1
  exact one_ne_zero h1

theorem frameInProof_64 (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := K)
  obtain ⟨D, hD⟩ := hL.frameCondition k K x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem linearIndependentGtSucc (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k K] (X : Frame k K) {n : ℕ} {f : Fin (n + 1) → K}
    (hf : LinearIndependent k f) : LinearIndependent k fun j : Fin n => X.D (f j.succ / f 0) := by
  have rEqZero := hf.ne_zero 0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hD : X.D (∑ j, c j • (f j.succ / f 0)) = 0 := by simpa [map_sum, map_smul] using hc
  obtain ⟨c0, hc0⟩ := fEqAlgebraMap_4 hL X hD
  have hsum : ∑ j, c j • f j.succ = algebraMap k K c0 * f 0 := by
    rw [← hc0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, div_mul_cancel₀ _ rEqZero]
  have hCombIdentity : ∑ j, (Fin.cons (-c0) c : Fin (n + 1) → k) j • f j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum, neg_smul, Algebra.smul_def]
    ring
  intro j
  simpa using Fintype.linearIndependent_iff.mp hf _ hCombIdentity j.succ

theorem linearIndependentInProof_31 (D : Derivation k K K) {n : ℕ} (w : Fin (n + 1) → K) (hw0 : w 0 ≠ 0)
    (hg : LinearIndependent k fun j : Fin n => D (w j.succ / w 0)) : LinearIndependent k w := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  have h1 : a 0 • (1 : K) + ∑ j : Fin n, a j.succ • (w j.succ / w 0) = 0 := by
    have h2 := congrArg (· / w 0) ha
    simp only [zero_div, add_div, Finset.sum_div, smul_div_assoc, div_self hw0] at h2
    exact h2
  have h3 := congrArg D h1
  simp only [map_add, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, zero_add, map_sum,
    map_zero] at h3
  have hs := hg _ h3
  have h0 : a 0 = 0 := by
    simp only [hs, zero_smul, Finset.sum_const_zero, add_zero] at ha
    exact (smul_eq_zero.mp ha).resolve_right hw0
  intro j
  exact Fin.cases h0 hs j

end LinearIndependentEmptyTypeSmulDivTheory

theorem unfoldIndep : FamQuantitativeCondition_2 := by
  intro hL ofSymmApply hLinearIndependentGt
  unfold Indep UltrafilterSubfieldCondition_2
  intro I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ subfieldInProof_129 r
  obtain ⟨X₀⟩ := LinearIndependentEmptyTypeSmulDivTheory.frameInProof_64 hL (k := k₀) (K := F₀)
  obtain ⟨X, hX⟩ := hLinearIndependentGt I U k₀ F₀ k F φ Φ subfieldInProof_129 X₀
  induction r with
  | zero => intro f _; exact .of_forall fun i => linearIndependent_empty_type
  | succ n ih =>
    intro f hf
    have rEqZero := hf.ne_zero 0
    filter_upwards [ih _ (LinearIndependentEmptyTypeSmulDivTheory.linearIndependentGtSucc hL X₀ hf), hX, subfieldInProof_129.hom.lamNeZero rEqZero,
      eventually_all.mpr fun j : Fin n => subfieldInProof_129.hom.evalLePow (f j.succ) (f 0),
      eventually_all.mpr fun j : Fin n =>
        ofSymmApply I U k₀ F₀ k F φ Φ subfieldInProof_129 X₀ (fun i => (X i).D) (f j.succ / f 0)] with i h1 h2 h3 h4 h5
    refine LinearIndependentEmptyTypeSmulDivTheory.linearIndependentInProof_31 (X i).D _ h3 ?_
    convert h1 using 1
    funext j
    rw [← h4 j, h5 j, ← h2, (X i).hD, mul_one]

end Arithmetic.Parshin.UnivFilterCondition
