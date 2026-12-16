module
public import P.ThetaIntegralModels.SiegelModularForms.OpensLeExp
public import P.ThetaIntegralModels.SiegelModularForms.SiegelAct
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem subalgebraOpensHH {M d : ℕ} {G F : subalgebraOpens g} (hG : G ∈ subalgebraSubalgebraOpens g M)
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

private theorem submoduleSpanInduction_15 {M d : ℕ} {G : subalgebraOpens g} (hG : G ∈ submoduleSubalgebraOpens g M d) :
    MatrixOpensCondition d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact subalgebraOpens_10 d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem opensLeExp_3 {M d : ℕ}
    (hb : ∀ F : subalgebraOpens g, F ∈ subalgebraSubalgebraOpens g M → MatrixOpensCondition d F →
      ∃ C : ℝ, ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * ‖fun a => (expInProof_5 M a).1 x‖ ^ d)
    {G : subalgebraOpens g} (hG : G ∈ submoduleSubalgebraOpens g M d) :
    ∃ C : ℝ, ∀ x : opensInProof g, ‖G.1 x‖ ≤ C * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : subalgebraOpens g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem preimageEqF_2 {M d : ℕ} {F : subalgebraOpens g}
    (hF : F ∈ submoduleSubalgebraOpens g M d) : ∃ T : Finset (subalgebraOpens g), (∀ G ∈ T, G ∈ submoduleSubalgebraOpens g M d) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ T, Γ.preimageImpl G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (subalgebraOpens g), (∀ G ∈ S, G ∈ submoduleSubalgebraOpens g M d) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ S, Γ.preimageImpl G = (P i).1 := by
    intro i
    obtain ⟨hPR, hNatDegreeLeN⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := preimageEqF hPR
    refine ⟨S.filter fun G => MatrixOpensCondition d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨hBallMembership_3, differentiableAtInProof_33⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G hBallMembership_3, differentiableAtInProof_33⟩
    · obtain ⟨G, hBallMembership_3, errInProof_15⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨hBallMembership_3, subalgebraOpensHH (hSR G hBallMembership_3) Γ errInProof_15 hNatDegreeLeN⟩, errInProof_15⟩
  choose S ltMaxOfLtRight_2 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ltMaxOfLtRight_2 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G hBallMembership_3 errInProof_15 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 hBallMembership_3, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, errInProof_15]

theorem fNeSubalgebraOpens {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ submoduleSubalgebraOpens g M d → F ≠ 0 →
      ∃ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g) (x₀ : opensInProof g) (S : ℝ),
        G ∈ submoduleSubalgebraOpens g M d ∧ Γ.preimageImpl G = F ∧ x₀.1 none = 1 ∧ SiegelCondition c (matrixInProof_68 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : opensInProof g, ‖G.1 y‖ ≤ S * ‖fun a => (expInProof_5 M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have hred : MatrixSiegelCondition_53 g M c := hL.infInProof_2 le_rfl
  have hden : ∀ x : opensInProof g, 0 ≤ ‖fun a => (expInProof_5 M a).1 x‖ ^ d := fun x => by positivity
  have infinitePlaceInProof_41 : ∀ G ∈ submoduleSubalgebraOpens g M d, BddAbove (Set.range fun x : opensInProof g =>
      ‖G.1 x‖ / ‖fun a => (expInProof_5 M a).1 x‖ ^ d) ∧ ∀ x : opensInProof g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (expInProof_5 M a).1 x‖ ^ d * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := opensLeExp_3 (opensLeExp hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : subalgebraOpens g → ℝ := fun G => ⨆ x : opensInProof g, ‖G.1 x‖ / ‖fun a => (expInProof_5 M a).1 x‖ ^ d
  have hs : ∀ G ∈ submoduleSubalgebraOpens g M d, ∀ x : opensInProof g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (expInProof_5 M a).1 x‖ ^ d :=
    fun G hG x => ((infinitePlaceInProof_41 G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (infinitePlaceInProof_41 G hG).1 x) (hden x))
  obtain ⟨T, hIdealEqTop_3, hT⟩ := preimageEqF_2 hF
  set T' := T.filter fun G => ∃ Γ : ContDiffOnContDiffOnOpensPermData g M, Γ.preimageImpl G = F with hT'
  have hmem : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ T → Γ.preimageImpl G = F → G ∈ T' :=
    fun Γ G hG errInProof_15 => Finset.mem_filter.2 ⟨hG, Γ, errInProof_15⟩
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  let x₁ : opensInProof g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (opensInProof g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := hred (matrixInProof_68 x₁.1) x₁.2
  obtain ⟨G₀, hLtMaxOfLtRight_4, hLtMaxOfLtRight_3⟩ := hT Γ₀
  have hNeInProof : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ hLtMaxOfLtRight_4 hLtMaxOfLtRight_3⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' hNeInProof s
  set S := T'.sup' hNeInProof s with hSdef
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : opensInProof g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← hLtMaxOfLtRight_3, h0, map_zero]
  have hSPos : 0 < S := by
    have hLtMaxOfLtRight := hIdealEqTop_3 G₀ hLtMaxOfLtRight_4
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have hd0Impl : 0 < ‖fun a => (expInProof_5 M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(infinitePlaceInProof_41 G₀ hLtMaxOfLtRight).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (expInProof_5 M a).1 y₀‖ ^ d := div_pos hpos hd0Impl
      _ ≤ s G₀ := le_ciSup (infinitePlaceInProof_41 G₀ hLtMaxOfLtRight).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ hLtMaxOfLtRight_4 hLtMaxOfLtRight_3)
  obtain ⟨y, hy⟩ : ∃ y : opensInProof g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (expInProof_5 M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self hSPos)
  obtain ⟨Γ₁, hSubMembershipBound⟩ := (Finset.mem_filter.1 hG₁).2
  have hMemFilterIdentity_31 := hIdealEqTop_3 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (expInProof_5 M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((infinitePlaceInProof_41 G₁ hMemFilterIdentity_31).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', hLe_67⟩ := hred (matrixInProof_68 y.1) y.2
  obtain ⟨G, hGT, errInProof_15⟩ := hT (Γ'.siegelAct_2 Γ₁)
  have hPreimageIdentity : Γ'.preimageImpl G = G₁ :=
    Γ₁.injectivePreimage (by rw [← ContDiffOnContDiffOnOpensPermData.siegelActEqPreimage, errInProof_15, hSubMembershipBound])
  have hMvPolynomialEqZero := hIdealEqTop_3 G hGT
  obtain ⟨f, hf⟩ := submoduleSpanInduction_15 hMvPolynomialEqZero
  let y' : opensInProof g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have hMatrixEqAct_2 : matrixInProof_68 y'.1 = Γ'.act (matrixInProof_68 y.1) := Γ'.hMatrixEqAct y
  obtain ⟨x₀, hMatrixIdentity_238, hMatrixIdentity_237⟩ := matrixIdentity_48 (τ := matrixInProof_68 y'.1) y'.2 1
  have polynomialEval_19 : G.1 y' = G₁.1 y := by
    rw [← hPreimageIdentity]
    rfl
  have hθ : (fun a => (expInProof_5 M a).1 y') = y'.1 none • fun a => (expInProof_5 M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, expEqMatrix, expEqMatrix, hMatrixIdentity_238, hMatrixIdentity_237, one_mul]
  have hPderivEqPolynomial : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, hMatrixIdentity_238, hMatrixIdentity_237, one_pow, one_mul]
  have hEvalNeZero : y'.1 none ^ d * G.1 x₀ ≠ 0 := hPderivEqPolynomial ▸ polynomialEval_19 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul hEvalNeZero)
  have h1 : S / 2 * ‖fun a => (expInProof_5 M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [polynomialEval_19, show ‖fun a => (expInProof_5 M a).1 y'‖ = ‖fun a => (expInProof_5 M a).1 y‖ from
      Γ'.expIdentity_61 y]
    exact hy2
  refine ⟨Γ'.siegelAct_2 Γ₁, G, x₀, S, hMvPolynomialEqZero, errInProof_15, hMatrixIdentity_237, ?_, right_ne_zero_of_mul hEvalNeZero, ?_, fun z => ?_⟩
  · rw [hMatrixIdentity_238, hMatrixEqAct_2]
    exact hLe_67
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (expInProof_5 M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [hPderivEqPolynomial, norm_mul, norm_pow]
  · exact (hs G hMvPolynomialEqZero z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G hGT errInProof_15)) (hden z))

theorem fNeSubalgebraOpens_2 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ submoduleSubalgebraOpens g M d → F ≠ 0 →
      ∃ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g) (x₀ : opensInProof g) (S : ℝ),
        G ∈ submoduleSubalgebraOpens g M d ∧ Γ.preimageImpl G = F ∧ x₀.1 none = 1 ∧ SiegelCondition c (matrixInProof_68 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : opensInProof g, ‖G.1 y‖ ≤ S * ‖fun a => (expInProof_5 M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).matrixPosDef_2
  exact ⟨c, M₀, hc, fun M hMulEqOne_2 hM h4 => fNeSubalgebraOpens (hL M hMulEqOne_2 hM h4)⟩

end Arithmetic.AbelianHeights
