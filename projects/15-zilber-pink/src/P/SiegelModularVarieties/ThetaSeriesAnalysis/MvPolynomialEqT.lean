import P.SiegelModularVarieties.ThetaSeriesAnalysis.DetLog
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedSiegelBounds.C.CardAlgOfSizeCondition
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.DeprecatedContDiffTheory Matrix Complex Finset
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
variable {g : ℕ}

theorem symIdentity_2 {p : Pt g} (h : p.IsSymm) : sym (isTranscendenceBasisEqTrdeg p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => symLeMin _ l) fun l => (symIdentity_16 _ i j).trans ((symLeMin _ l).trans (h.apply i j))

theorem symEqLastCases (τ : submoduleInProof_9 g) (z : Fin g → ℂ) (w : ℂ) : sym (natDegreeEqQ τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  symIdentity_2 (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact symIdentity_16 _ _ _)

theorem mvPolynomialEqT : CardAlgOfSizeCondition := by
  intro g τ z w α
  have e : sym (natDegreeEqQ τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (natDegreeEqQ τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (natDegreeEqQ τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (natDegreeEqQ τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [symEqLastCases, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ h1 h2 h3 h4 h5
  have u : submonoidInProof_5 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have y0Impl : ∀ i j, (sym τ i j).im = iioInProof ν d i j := fun i j => (congrFun₂ a7 i j).trans (diagonalIdentity_4 ν d i j)
  have y1Impl : (sym τ).map im = of (iioInProof ν d) := Matrix.ext y0Impl
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have b1Impl : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (iioInProof ν d) *ᵥ α ≤ ∑ i, ∑ j, |matrixInProof_43 τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, matrixInProof_43, y0Impl]
    exact (mul_le_of_le_one_left (by positivity) (b1Impl i)).trans (mul_le_of_le_one_right (abs_nonneg _) (b1Impl j))
  have S0 : 0 ≤ ∑ i, ∑ j, |matrixInProof_43 τ i j| := by positivity
  have zMod_16 : ∀ i, d i ≤ ∑ i, ∑ j, |matrixInProof_43 τ i j| := fun i => (iioIdentityMulOneLe u a4Impl i).trans ((y0Impl i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |matrixInProof_43 τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |matrixInProof_43 τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, y1Impl]
    simp only [mulVec, dotProduct, of_apply, iioInProof, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (natDegreeIdentity (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => symIdentity_16 _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (absSumLeSumAbsSumLeCardNsmul univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, a4Impl _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [zMod_16 i], ackBound_2 _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, ackBound_3 _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((diagonalIdentity_4 _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact y0Impl _ _

end MixedSiegelBounds.C.CardAlgOfSizeCondition
