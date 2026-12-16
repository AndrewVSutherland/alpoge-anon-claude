import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

lemma univFilterIdentity_10 (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : univFilter_4 z = finitePlaceEqFinrank w := by
  apply Finset.ext; intro i
  simp only [univFilter_4, finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aevalEqMul_5 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (mvPolynomialInProof_72 w c j) = if j < w then η j - (c j : FractionRingMvPolynomialCarrier) * η w else η j := by
  unfold mvPolynomialInProof_72
  split_ifs <;> simp

lemma sumIdentity_790 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (d0 : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (s : Finset (Fin 10))
    (a : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (x : FractionRingMvPolynomialCarrier) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

namespace IsogenyEstimates.X

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

theorem inlInr_99 (h1a : MvPolynomialVarsCondition) (h1b : MvPolynomialBindCondition) (mvPowerSeries_50 : CharZeroMvPolynomialCondition_25) : CharZeroDerivationCondition_14 := by
  intro F _ _ z δ ξ m FractionRingMvPolynomialCarrier _ _ η hG w hw l d hd hex inlInr_2 hVarsSubsetUniv hdegImpl
  classical
  have hsbImpl := MaxSynthPendingDepthLtDefTheory.univFilterIdentity_10 z w hw
  have inlInr : inlInr_2 ≠ 0 := by
    rintro rfl; simp at hdegImpl
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, hilImpl⟩ := hex
    by_cases hCircleIntegrableEqBy : i = w
    · left; rw [← hCircleIntegrableEqBy]; exact hilImpl
    · right
      refine ⟨i, ?_, hilImpl⟩
      rcases lt_or_gt_of_ne hCircleIntegrableEqBy with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, hNeInProof, hlead⟩ :=
    h1a 10 w inlInr_2 inlInr (hsbImpl ▸ hVarsSubsetUniv) FractionRingMvPolynomialCarrier (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (inlInr_2.totalDegree + 1) hcb inlInr_2).1]; exact hdegImpl
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier := d w + ∑ i ∈ s, (c i : FractionRingMvPolynomialCarrier) • d i with hD
  have hwz : w.val < z := by omega
  have hLtDef : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [MaxSynthPendingDepthLtDefTheory.aevalEqMul_5, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have hagreeImpl : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, MaxSynthPendingDepthLtDefTheory.sumIdentity_790]
    by_cases hValuationLeOne_2 : j = w
    · subst hValuationLeOne_2
      rw [hLtDef, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have hjltImpl : j < w := by
        rcases lt_or_gt_of_ne hValuationLeOne_2 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [MaxSynthPendingDepthLtDefTheory.aevalEqMul_5, if_pos hjltImpl, if_neg hValuationLeOne_2, map_sub, Derivation.leibniz,
        hLtDef, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : FractionRingMvPolynomialCarrier)) = 0 := by
        have : ((c j : FractionRingMvPolynomialCarrier)) = algebraMap ℚ FractionRingMvPolynomialCarrier (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg hValuationLeOne_2, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjltImpl⟩
  have hE : DetIdentityCondition z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, hagreeImpl j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := mvPowerSeries_50 F FractionRingMvPolynomialCarrier z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have hDBound : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [hDBound, hD, MaxSynthPendingDepthLtDefTheory.sumIdentity_790]
  convert hNeInProof using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end IsogenyEstimates.X
