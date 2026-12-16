module

public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module ThetaEmbeddingBounds

theorem subalgebraFMembership : SubalgebraSubalgebraRangeCondition := by
  intro M₀ naturalInProof_72 D subalgebraInProof_5 hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg fMembership S hS m hm
  obtain ⟨_, hIcoMembership⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, hfieldImpl⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have carrierInProof_16 := h₄ D' d
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, hdescInProof⟩ := fMembership
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, hdegImpl, hi, hy, hζ, isOfFinAddOrderInProof_6, hunr⟩ :=
    hfieldImpl K A σ Ω S hd rfl mvPowerSeriesPderiv hdescInProof hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω mvPowerSeriesPderiv hdescInProof L j i y hi hy isOfFinAddOrderInProof_6
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, hBy⟩ := id hdescInProof
  have hdefImpl := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N mvPowerSeriesPderiv hBy L j i y hi hy isOfFinAddOrderInProof_6
  have hL := hIcoMembership M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω mvPowerSeriesPderiv L i y rfl hy hζ hdefImpl
    F ρ hρ m' hm'
  have hdisc := carrierInProof_16 K L hd hdegImpl S hunr
  have algebraMapInProof_150 : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d hdegImpl
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (naturalInProof_72 A.dim n M d' : ℝ)
  have hFinrankEqLeAbsSelf : (naturalInProof_72 A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (naturalInProof_72 A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le algebraMapInProof_150))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have hBd : B * subalgebraInProof_5 D' d ≤ B * |subalgebraInProof_5 D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hrestImpl : 0 ≤ B * |subalgebraInProof_5 D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have hRealEqTrue : B * Real.log |(discr L : ℝ)| + (naturalInProof_72 A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |subalgebraInProof_5 D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + subalgebraInProof_5 D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.eReal ≤
      ((k * (B * X + (B * |subalgebraInProof_5 D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 hRealEqTrue))
  have hbound := xLeEReal_2 (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |subalgebraInProof_5 D' d| + T ≤ (subalgebraRange M₀ naturalInProof_72 D subalgebraInProof_5 A.dim n d : ℝ) := by
    unfold subalgebraRange
    exact Nat.le_ceil _
  linarith

end Arithmetic.AbelianHeights
