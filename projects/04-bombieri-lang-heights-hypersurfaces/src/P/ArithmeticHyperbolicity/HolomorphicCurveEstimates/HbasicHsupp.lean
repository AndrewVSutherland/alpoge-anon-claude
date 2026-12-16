import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.LsmulEqZero
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.TendstoGtAtTop
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.TendstoGtELpNorm

noncomputable section

namespace Arithmetic.Hyperbolic

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev ArithmeticHyperbolicCarrier_2 (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def contDiffEqFderiv (n k : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def spaceInProof_10 {n : ℕ} (k : ℕ) (f : Space n → ℂ) : Space n → ℂ :=
  (contDiffEqFderiv n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma rOutLeOne {n : ℕ} (k : ℕ) : (contDiffEqFderiv n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma normedEqZero {n : ℕ} (k : ℕ) (t : Space n) (ht : 1 ≤ ‖t‖) :
    (contDiffEqFderiv n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((contDiffEqFderiv n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (rOutLeOne k).trans ht
  simpa using h

private lemma spaceEqZero_2 {n : ℕ} {f : Space n → ℂ} {R : ℝ} (hf : ∀ x : Space n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : Space n) (hy : R + 1 < ‖y‖) : spaceInProof_10 k f y = 0 :=
  ConvolutionExistsAtConvolutionTheory.lsmulEqZero (normedEqZero k) hf y hy

private lemma univSpace {n : ℕ} {f : Space n → ℂ} {R : ℝ} (hf : ∀ x : Space n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : ContDiffHasCompactSupportCondition univ (spaceInProof_10 k f) := by
  refine ⟨ConvolutionExistsAtConvolutionTheory.contDiffLsmul ((contDiffEqFderiv n k).contDiff_normed (μ := volume))
    ((contDiffEqFderiv n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact spaceEqZero_2 hf k y (by simpa using hy)

private lemma tendstoGtELpNorm_2 {n : ℕ} {f : Space n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => spaceInProof_10 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine AeConvolutionTendstoRightOfLocallyTheory.tendstoGtELpNorm (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma spaceIdentity_8 {n : ℕ} {α : Fin n → Space n → ℂ} {β : Space n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, ContDiffHasCompactSupportCondition univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * endInProof_2 θ y (tendstoGtAtTop_3 j))
    (k : ℕ) (y : Space n) : ∑ j, endInProof_2 (spaceInProof_10 k (α j)) y (tendstoGtAtTop_3 j) = spaceInProof_10 k β y := by
  have hθ := ConvolutionExistsAtConvolutionTheory.univGtSub ((contDiffEqFderiv n k).contDiff_normed (μ := volume))
    ((contDiffEqFderiv n k).hasCompactSupport_normed (μ := volume)) y
  simp only [spaceInProof_10, ConvolutionExistsAtConvolutionTheory.lsmulEqIntegral_2 ((contDiffEqFderiv n k).contDiff_normed (μ := volume))
    ((contDiffEqFderiv n k).hasCompactSupport_normed (μ := volume)) (hα _), ConvolutionExistsAtConvolutionTheory.lsmulEqIntegral,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => ConvolutionExistsAtConvolutionTheory.integrableGtMul_2 (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma fderivEqSpace {n : ℕ} {α : Fin n → Space n → ℂ} {g : Space n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, ContDiffHasCompactSupportCondition univ θ → ∫ y, g y * θ y = -∫ y, (α l y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α j y * fderivInProof_2 θ y (tendstoGtAtTop_3 l)))
    (k : ℕ) (y : Space n) :
    fderivInProof_2 (spaceInProof_10 k (α l)) y (tendstoGtAtTop_3 j) - fderivInProof_2 (spaceInProof_10 k (α j)) y (tendstoGtAtTop_3 l) = spaceInProof_10 k g y := by
  have hθ := ConvolutionExistsAtConvolutionTheory.univGtSub ((contDiffEqFderiv n k).contDiff_normed (μ := volume))
    ((contDiffEqFderiv n k).hasCompactSupport_normed (μ := volume)) y
  simp only [spaceInProof_10, ConvolutionExistsAtConvolutionTheory.lsmulEqIntegral_3 ((contDiffEqFderiv n k).contDiff_normed (μ := volume))
    ((contDiffEqFderiv n k).hasCompactSupport_normed (μ := volume)) (hα _), ConvolutionExistsAtConvolutionTheory.lsmulEqIntegral,
    hw _ hθ]
  rw [integral_sub (ConvolutionExistsAtConvolutionTheory.integrableGtMul (hα l) hθ _)
    (ConvolutionExistsAtConvolutionTheory.integrableGtMul (hα j) hθ _)]
  ring

private lemma subLeNorm_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma normBoundInProof_99 (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def fderivInl_2 {n : ℕ} (φ : Space n → ℝ) (y : Space n) (w : ArithmeticHyperbolicCarrier_2 n → ℂ) : ℝ :=
  fderivInProof φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def inrInl_47 {n : ℕ} (φ : Space n → ℝ) (y : Space n) (w : ArithmeticHyperbolicCarrier_2 n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def intersectionComponents {n : ℕ} (α : Fin n → Space n → ℂ) (β : Space n → ℂ) (γ : Fin n → Fin n → Space n → ℂ)
    (y : Space n) : ArithmeticHyperbolicCarrier_2 n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma fderivSpace {n : ℕ} (f : Space n → ℝ) (y a b : Space n) :
    |fderivInProof f y a - fderivInProof f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : Space n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := subLeNorm_4 B a b
  have h2 := subLeNorm_4 B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : fderivInProof f y a - fderivInProof f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [fderivInProof, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma normGtInl {n : ℕ} (w : ArithmeticHyperbolicCarrier_2 n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma inrLeSum {n : ℕ} (d : Fin n → ℂ) (w : ArithmeticHyperbolicCarrier_2 n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma inrInlExp {n : ℕ} (φ : Space n → ℝ) (y : Space n) (a b : ArithmeticHyperbolicCarrier_2 n → ℂ) :
    |inrInl_47 φ y a - inrInl_47 φ y b| ≤ ((1 + ∑ j, ‖endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j)
  set S := ∑ j, ‖d j‖
  set L : (ArithmeticHyperbolicCarrier_2 n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (normBoundInProof_99 _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact inrLeSum d _
          · exact inrLeSum d _
          · exact inrLeSum d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (normBoundInProof_99 _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : inrInl_47 φ y a - inrInl_47 φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [inrInl_47, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma fderivInlEqZero {n : ℕ} (φ : Space n → ℝ) (y : Space n) : fderivInl_2 φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : ArithmeticHyperbolicCarrier_2 n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [fderivInl_2, h, fderivInProof, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma inrInlEqZero_2 {n : ℕ} (φ : Space n → ℝ) (y : Space n) : inrInl_47 φ y 0 = 0 := by
  simp [inrInl_47]

theorem hbasicHsupp : ArithmeticHyperbolicCondition_24 := by
  intro _ hbasic n φ α β γ R hφ hα hβ hγ hsupp fderivInProof_21
  have hElimInrGtAdd : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have hFalseIdentity_2 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have realInProof_103 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have hLatticeEqHL : ∀ x : Space n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have hMaxIdentity_4 : ∀ j, ∀ x : Space n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have hHsuppIdentity : ∀ j l, ∀ x : Space n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → Space n → ArithmeticHyperbolicCarrier_2 n → ℂ := fun k =>
    intersectionComponents (fun j => spaceInProof_10 k (α j)) (spaceInProof_10 k β) (fun j l => spaceInProof_10 k (γ j l))
  set v : Space n → ArithmeticHyperbolicCarrier_2 n → ℂ := intersectionComponents α β γ
  have hk : ∀ k, ∫ y, fderivInl_2 φ y (u k y) ≤ ∫ y, inrInl_47 φ y (u k y) := by
    intro k
    have h := hbasic n φ (fun j => spaceInProof_10 k (α j)) hφ (fun j => univSpace (hMaxIdentity_4 j) (hElimInrGtAdd j) k)
    have hd : ∀ j l y, fderivInProof_2 (spaceInProof_10 k (α l)) y (tendstoGtAtTop_3 j) - fderivInProof_2 (spaceInProof_10 k (α j)) y (tendstoGtAtTop_3 l) =
        spaceInProof_10 k (γ j l) y := fun j l y => fderivEqSpace hElimInrGtAdd (fun θ hθ => (fderivInProof_21 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, endInProof_2 (spaceInProof_10 k (α j)) y (tendstoGtAtTop_3 j) = spaceInProof_10 k β y :=
      spaceIdentity_8 hElimInrGtAdd (fun θ hθ => (fderivInProof_21 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) := fun j => by
    unfold endInProof_2; fun_prop
  set K : Set (Space n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hConstantCoeffEqZero := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have hKMembership_3 : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact spaceEqZero_2 (hMaxIdentity_4 j) k y hy'
    · exact spaceEqZero_2 hLatticeEqHL k y hy'
    · exact spaceEqZero_2 (hHsuppIdentity j l) k y hy'
  have hValueEqZero_23 : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hMaxIdentity_4 j y hy'
    · exact hLatticeEqHL y hy'
    · exact hHsuppIdentity j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact AeConvolutionTendstoRightOfLocallyTheory.memLpNormed _ (hα j)
    · exact AeConvolutionTendstoRightOfLocallyTheory.memLpNormed _ hβ
    · exact AeConvolutionTendstoRightOfLocallyTheory.memLpNormed _ (hγ j l)
  have hvImpl : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact tendstoGtELpNorm_2 (hα j)
    · exact tendstoGtELpNorm_2 hβ
    · exact tendstoGtELpNorm_2 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, fderivInl_2 φ y (u k y)) atTop (𝓝 (∫ y, fderivInl_2 φ y (v y))) := by
    refine ELpNormAddLeELpNormConstSmulTheory.tendstoGtAtTop_49 _ ?_ K (M / 2) (fun y hy a b => ?_)
      (fderivInlEqZero φ) hu hvImpl hKMembership_3 hValueEqZero_23 hlim
    · unfold fderivInl_2 fderivInProof; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [fderivInl_2]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |fderivInProof φ y (fun j => a (Sum.inl j)) - fderivInProof φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact fderivSpace φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact normGtInl (a - b)
            · exact normGtInl a
            · exact normGtInl b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, inrInl_47 φ y (u k y)) atTop (𝓝 (∫ y, inrInl_47 φ y (v y))) := by
    refine ELpNormAddLeELpNormConstSmulTheory.tendstoGtAtTop_49 _ ?_ K N (fun y hy a b => ?_)
      (inrInlEqZero_2 φ) hu hvImpl hKMembership_3 hValueEqZero_23 hlim
    · have := hdc; unfold inrInl_47; fun_prop
    · refine (inrInlExp φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end Arithmetic.Hyperbolic
