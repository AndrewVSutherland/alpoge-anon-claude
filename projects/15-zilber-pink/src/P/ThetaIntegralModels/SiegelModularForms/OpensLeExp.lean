module
public import P.ThetaIntegralModels.SiegelModularForms.OpensLeNorm
public import P.ThetaIntegralModels.ThetaConstants.SiegelConditionLeNorm
public import P.ThetaIntegralModels.SiegelModularForms.SiegelAct
public import P.ThetaIntegralModels.SiegelModularForms.PreimageEqF
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem subalgebraOpensHH_2 {M d : ℕ} {G F : subalgebraOpens g} (hG : G ∈ subalgebraSubalgebraOpens g M)
    (Γ : ContDiffOnContDiffOnOpensPermData g M) (hΓ : Γ.preimageImpl G = F) (hF : MatrixOpensCondition d F) : MatrixOpensCondition d G := by
  obtain ⟨D, H, hH, rfl⟩ := subalgebraAlgebraMapMem g M G hG
  set H' : ℕ → subalgebraOpens g := fun e => if e < D then H e else 0 with hHImpl
  have hLtMaxOfLtRight_2 : ∀ e, MatrixOpensCondition e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [hHImpl, he] using (hH e).2
    · simpa [hHImpl, he] using subalgebraOpens_10 (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [hHImpl, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [hHImpl, Finset.mem_range.1 he]
  set K : ℕ → subalgebraOpens g := fun e => Γ.preimageImpl (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, MatrixOpensCondition e (K e) := fun e => by
    refine (Γ.preimageInProof (hLtMaxOfLtRight_2 e)).add (MatrixOpensCondition.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact subalgebraOpens_10 e
  have hRangeIdentity_19 : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := valueEqZero_168 hKf hRangeIdentity_19
  rw [hsum, Finset.sum_eq_single d]
  · exact hLtMaxOfLtRight_2 d
  · intro e he hed
    apply Γ.injectivePreimage
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem normBoundInProof_217 {M d : ℕ} {G : subalgebraOpens g} (hG : G ∈ subalgebraSubalgebraOpens_2 g M)
    (hd : MatrixOpensCondition d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : opensInProof g,
      SiegelCondition c (matrixInProof_68 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := opensLeNorm hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, valuationInProof_97, hz1Impl⟩ := matrixIdentity_48 hy.1 1
  have h1 := hC z (valuationInProof_97 ▸ hy)
  rw [hf z, hz1Impl, valuationInProof_97, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (matrixInProof_68 y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem opensLeExp {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M → MatrixOpensCondition d F →
      ∃ C : ℝ, ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := by
  have hc := hL.matrixPosDef_2
  have hM := hL.aIdentity
  have hA := hL.factorialCondition
  intro d F hF finiteDimensionalInProof_43
  set c₀ : ℝ := 1 / 2 with expLtExp
  have hc₀ : 0 < c₀ := by norm_num [expLtExp]
  obtain ⟨S, hSR, hS⟩ := preimageEqF hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (MatrixOpensCondition d G → ∀ y : opensInProof g,
      SiegelCondition c (matrixInProof_68 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : MatrixOpensCondition d G
    · obtain ⟨K, hK0, hK⟩ :=
        normBoundInProof_217 (sInfLeSubsetAdjoinLe g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have hRangeEqSumNonneg : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.infInProof_2 le_rfl (matrixInProof_68 x.1) x.2
  obtain ⟨G, hBallMembership_3, errInProof_15⟩ := hS Γ
  have differentiableAtInProof_33 := subalgebraOpensHH_2 (hSR G hBallMembership_3) Γ errInProof_15 finiteDimensionalInProof_43
  let x' : opensInProof g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : matrixInProof_68 x'.1 = Γ.act (matrixInProof_68 x.1) := Γ.hMatrixEqAct x
  have hstalk : F.1 x = G.1 x' := by
    rw [← errInProof_15]
    rfl
  have hb := hK G hBallMembership_3 differentiableAtInProof_33 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := normBoundInProof_28 hM hA _ hΓ
  have hn : ‖fun a => (expInProof_5 M a).1 x'‖ = ‖fun a => (expInProof_5 M a).1 x‖ := Γ.expIdentity_61 x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (expInProof_5 M a).1 x‖ := by
    have h1 : ‖(expInProof_5 M a).1 x'‖ ≤ ‖fun a => (expInProof_5 M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (expInProof_5 M a).1 x') a
    rw [expEqMatrix, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖expInProof M (Γ.act (matrixInProof_68 x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G hBallMembership_3 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, hBallMembership_3⟩)
  rw [hstalk]
  calc ‖G.1 x'‖ ≤ K G hBallMembership_3 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (expInProof_5 M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem opensLeExp_2 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M → MatrixOpensCondition d F →
      ∃ C : ℝ, ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hMulEqOne_2 hM h4 => opensLeExp (hOneBound_23 M hMulEqOne_2 hM h4)⟩

end Arithmetic.AbelianHeights
