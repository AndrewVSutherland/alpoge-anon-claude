import P.BombieriLangHeights.HeightTransferSites.NumberFieldSubalgebraCondition
import P.BombieriLangHeights.HeightTransferSites.Chart2
import P.BombieriLangHeights.HeightTransferSites.BGtFinrank

namespace Arithmetic.TwoTopTheory

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer

theorem finFactorialBound (two : NumberFieldSubalgebraCondition_7) {G G₁ G' : ℕ → ℕ} (hG : ValuationCondition G) (hL : Lift G₁ G') (bGt : SizeCalculus.ModelCondition G)
    (algebraicIndependentGtIdeal : PrimeCharPCondition G G₁) (impArithmeticGt : MvPolynomialDataCondition_4 G) : MvPolynomialBoundedDegreeCondition_20 G' := by
  intro g M E ρ hM hE fin factorialBound F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := algebraicIndependentGtIdeal (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.powBoundInProof_4 (i := 1) (hL.1.addBound_4 _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.bLePow i s
  have hz : X.x ∈ degreeLeFinrank E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := bGt.2.2.2.2.2.2.2.2.1 X.indepInProof_4 s _ X.x X.T P rfl hX
      (boundedDegree (by omega) (hE P hP)) h
    exact free ⟨H, H₀, boundedDegree (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, ContainsSpecialLinearImpl X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.topIdentity_11 n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := algebraMapEqMatrixDependent X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨ValuationNatAbsCondition.valuationEqOne_15 h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.mulLeMax (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        containsSpecialLinear_9 X bGt.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := factorialBound X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (impArithmeticGt (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.add_memInProof (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, boundedDegreeMvPolynomial_2⟩, fun i => boundedDegree one (boundedDegreeMvPolynomial i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).formInProof) F y sp).resolve_left
    fun h => free (exceptionalInProof (hG.up (hG.powBoundInProof_4 le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.powBoundInProof_4 (hG.add_memInProof le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.add_memInProof hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (oneLeLog_3 F))
  rw [show count (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end Arithmetic.TwoTopTheory
