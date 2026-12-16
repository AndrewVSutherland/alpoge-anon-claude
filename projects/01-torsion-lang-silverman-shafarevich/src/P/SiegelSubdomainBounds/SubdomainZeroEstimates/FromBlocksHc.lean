import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
variable {g : ℕ}

private lemma posDefInProof_26 {y : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hy : y.IsSymm)
    (hε : 0 < ε) (h : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) : y.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hy
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hs : 0 < ∑ j, x j ^ 2 :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos hε hs) (h x)

private lemma sqrtIdentity_17 (y : Matrix (Fin g) (Fin g) ℝ) {m : Fin g → ℝ}
    (hm : 0 < ∑ i, m i ^ 2) :
    ∑ i, ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) i ^ 2 = 1 ∧
      m ⬝ᵥ y *ᵥ m = (∑ i, m i ^ 2) *
        (((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) ⬝ᵥ y *ᵥ ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m)) := by
  have hsq : (Real.sqrt (∑ j, m j ^ 2))⁻¹ ^ 2 = (∑ j, m j ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hm.le]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
    exact inv_mul_cancel₀ hm.ne'
  · have key : (Real.sqrt (∑ j, m j ^ 2))⁻¹ * (Real.sqrt (∑ j, m j ^ 2))⁻¹ = (∑ j, m j ^ 2)⁻¹ := by
      rw [← sq, hsq]
    have hinv : (∑ j, m j ^ 2) * (∑ j, m j ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linear_combination (-((∑ j, m j ^ 2) * (m ⬝ᵥ y *ᵥ m))) * key - (m ⬝ᵥ y *ᵥ m) * hinv

private lemma sumBound_229 {K : Set (Pt g)} (hK : IsCompact K)
    (hpos : ∀ τ ∈ K, (τ.map im).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ K, ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m := by
  set S : Set (Fin g → ℝ) := {m | ∑ i, m i ^ 2 = 1}
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℝ)) (r := 1)).subset fun m hm => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      calc m i ^ 2 ≤ ∑ j, m j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (m j)) (Finset.mem_univ i)
        _ = 1 := hm
  set F : Pt g × (Fin g → ℝ) → ℝ := fun p => p.2 ⬝ᵥ p.1.map im *ᵥ p.2
  have hF : Continuous F := by
    simp only [F, dotProduct, mulVec, Matrix.map_apply]
    fun_prop
  have hzeroImpl : ∀ m : Fin g → ℝ, ¬ 0 < ∑ i, m i ^ 2 → m = 0 := by
    intro m hm
    have h0 : ∑ i, m i ^ 2 = 0 :=
      le_antisymm (not_lt.mp hm) (Finset.sum_nonneg fun i _ => sq_nonneg (m i))
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (m j)).mp h0 i (Finset.mem_univ i))
  by_cases hNeInProof : (K ×ˢ S).Nonempty
  · obtain ⟨p, hp, hminImpl⟩ := (hK.prod hS).exists_isMinOn hNeInProof hF.continuousOn
    refine ⟨F p, ?_, fun τ hτ m => ?_⟩
    · have hp2 : p.2 ≠ 0 := by
        intro h
        have := hp.2
        simp [S, h] at this
      have := (posDef_iff_dotProduct_mulVec.mp (hpos p.1 hp.1)).2 hp2
      simpa [F, star_trivial] using this
    · by_cases hm : 0 < ∑ i, m i ^ 2
      · obtain ⟨hu, he⟩ := sqrtIdentity_17 (τ.map im) hm
        have hle : F p ≤ F (τ, _) := hminImpl (Set.mk_mem_prod hτ hu)
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_left hle hm.le
      · simp [hzeroImpl m hm]
  · refine ⟨1, one_pos, fun τ hτ m => ?_⟩
    by_cases hm : 0 < ∑ i, m i ^ 2
    · exact absurd ⟨(τ, _), Set.mk_mem_prod hτ (sqrtIdentity_17 (τ.map im) hm).1⟩ hNeInProof
    · simp [hzeroImpl m hm]

private lemma sumBound_166 {y y' : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hy : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (valuationAlgebraMap_5 : ∀ i j, |y' i j - y i j| ≤ ε / (2 * (g + 1))) :
    ∀ m : Fin g → ℝ, ε / 2 * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y' *ᵥ m := by
  intro m
  set δ := ε / (2 * (g + 1))
  have hδ : 0 ≤ δ := by positivity
  have h1 : |m ⬝ᵥ (y' - y) *ᵥ m| ≤ ∑ i, ∑ j, δ * ((m i ^ 2 + m j ^ 2) / 2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, Matrix.sub_apply]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc |m i| * (|y' i j - y i j| * |m j|) = |y' i j - y i j| * (|m i| * |m j|) := by ring
      _ ≤ δ * ((m i ^ 2 + m j ^ 2) / 2) :=
        mul_le_mul (valuationAlgebraMap_5 i j) h2 (by positivity) hδ
  have h2 : ∑ i : Fin g, ∑ j : Fin g, δ * ((m i ^ 2 + m j ^ 2) / 2) =
      δ * g * ∑ i, m i ^ 2 := by
    simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    ring
  have h3 : δ * g ≤ ε / 2 := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs : 0 ≤ ∑ i, m i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (m i)
  have e : m ⬝ᵥ y' *ᵥ m = m ⬝ᵥ y *ᵥ m + m ⬝ᵥ (y' - y) *ᵥ m := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  nlinarith [hy m, neg_abs_le (m ⬝ᵥ (y' - y) *ᵥ m), mul_le_mul_of_nonneg_right h3 hs]

private def fromBlocksInProof_5 (B : Matrix (Fin g) (Fin g) ℤ) : matrixSymplecticGroup g ℤ := fromBlocks 1 B 0 1

private lemma fromBlocksMemSymplecticGroup_3 {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) :
    fromBlocksInProof_5 B ∈ symplecticGroup (Fin g) ℤ := by
  rw [fromBlocksInProof_5, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simpa using hB.eq

private lemma denEqOne_9 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Pt g) :
    arithmeticActionImpl (fromBlocksInProof_5 B) τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den (fromBlocksInProof_5 B) τ = 1 := by
  have hd : den (fromBlocksInProof_5 B) τ = 1 := by
    simp [den, fromBlocksInProof_5, fromBlocks_map, Matrix.map_one]
  refine ⟨?_, hd⟩
  rw [arithmeticActionImpl, hd]
  simp [fromBlocksInProof_5, fromBlocks_map, Matrix.map_one]

private lemma mulLeMulOfNonnegRightAbsNonneg {c c' : ℝ} {τ : Pt g} (hc' : 0 < c') (hle : c' ≤ c)
    (h : MatrixIsSymmHermiteHermiteData c τ) : MatrixIsSymmHermiteHermiteData c' τ := by
  obtain ⟨hs, hd, ho, hq, hr⟩ := h
  refine ⟨hs, fun i => hle.trans (hd i), fun i j => ?_, fun m => ?_, hr⟩
  · exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (ho i j)
  · refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (hq m)
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hc'.le.trans hle).trans (hd i)) (sq_nonneg _)

private lemma isCompactBound (c R : ℝ) (hc : 0 < c) :
    IsCompact {τ : Pt g | MatrixIsSymmHermiteHermiteData c τ ∧ relBoundArithmeticAction τ ≤ R} := by
  set T : Set (Pt g) := {τ | (∀ i j, τ j i = τ i j) ∧ (∀ i, c ≤ (τ i i).im) ∧
      (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
      (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧
      (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧ relBoundArithmeticAction τ ≤ R} with hT
  have hST : {τ : Pt g | MatrixIsSymmHermiteHermiteData c τ ∧ relBoundArithmeticAction τ ≤ R} = T := by
    ext τ
    constructor
    · rintro ⟨⟨hs, h1, h2, h3, h4⟩, hR⟩
      exact ⟨hs.1.apply, h1, h2, h3, h4, hR⟩
    · rintro ⟨hs, h1, h2, h3, h4, hR⟩
      have hsymm : τ.IsSymm := IsSymm.ext hs
      refine ⟨⟨⟨hsymm, posDefInProof_26 (hsymm.map _) (mul_pos hc hc) fun m => ?_⟩,
        h1, h2, h3, h4⟩, hR⟩
      refine le_trans ?_ (h3 m)
      rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc.le
      exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
  have he : ∀ i j, Continuous fun τ : Pt g => τ i j := continuous_id.matrix_elem
  have hclosed : IsClosed T := by
    simp only [hT, Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (he j i) (he i j)).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun m => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (he i i))
        continuous_const))))))
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_im.comp (he i i)).mul continuous_const)
    · simp only [dotProduct, mulVec, Matrix.map_apply]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetSum _ fun j _ => (Complex.continuous_im.comp (he i j)).mul continuous_const)
  have prodMulDistribHprod : T ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) := by
    rintro τ ⟨-, h1, h2, -, h4, hR⟩
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => mem_closedBall_zero_iff.2 ?_
    have hii : (τ i i).im ≤ R :=
      le_trans (Finset.single_le_sum (fun k _ => hc.le.trans (h1 k)) (Finset.mem_univ i)) hR
    have himImpl : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (h2 i j).trans hii
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) himImpl)
  rw [hST]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hclosed prodMulDistribHprod

private def matrixIsSymm_10 (B : Fin g → Fin g → ℤ) : submoduleAddSubmonoid g :=
  if h : (Matrix.of B).IsSymm then ⟨fromBlocksInProof_5 (Matrix.of B), fromBlocksMemSymplecticGroup_3 h⟩ else 1

private lemma symIdentity_41 {K : Set (Pt g)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ K, ∀ i j, ‖τ i j‖ ≤ M := by
  have h : ∀ i j, ∃ C : ℝ, ∀ τ ∈ K, ‖τ i j‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn (by fun_prop : Continuous fun τ : Pt g => τ i j).continuousOn
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, by positivity, fun τ hτ i j => ?_⟩
  calc ‖τ i j‖ ≤ |C i j| := (hC i j τ hτ).trans (le_abs_self _)
    _ ≤ ∑ j', |C i j'| :=
      Finset.single_le_sum (f := fun j' => |C i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |C i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |C i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma arithmeticActionPos (K : Set (Pt g)) (hKs : K ⊆ pNeEval g) (hK : IsCompact K) :
    ∃ (c : ℝ) (G : Finset (submoduleAddSubmonoid g)), 0 < c ∧ ∀ τ ∈ K, ∃ γ ∈ G, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨ε, hε, hlowImpl⟩ := sumBound_229 hK fun τ hτ => (hKs hτ).2
  obtain ⟨M, hM, hbdImpl⟩ := symIdentity_41 hK
  set N : ℤ := (⌈M⌉₊ : ℤ) + 1
  set c : ℝ := ε / (M + 1)
  have hM1 : 0 < M + 1 := by linarith
  have hc : 0 < c := div_pos hε hM1
  have realInProof_113 : c ≤ ε := div_le_self hε.le (by linarith)
  have hcM : c * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM1]
    nlinarith
  refine ⟨c, (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-N) N).image
    matrixIsSymm_10, hc, fun τ hτ => ?_⟩
  have hsymm : τ.IsSymm := (hKs hτ).1
  set B : Fin g → Fin g → ℤ := fun i j => -round (τ i j).re
  have hB : (Matrix.of B).IsSymm := by
    ext i j
    have := congrFun (congrFun hsymm i) j
    simp only [Matrix.transpose_apply] at this
    simp [B, Matrix.transpose_apply, this]
  have hγ : (matrixIsSymm_10 B).1 = fromBlocksInProof_5 (Matrix.of B) := by
    simp [matrixIsSymm_10, hB]
  refine ⟨matrixIsSymm_10 B, Finset.mem_image.2 ⟨B, ?_, rfl⟩, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j
    have h1 := abs_sub_round (τ i j).re
    have h2 : |(τ i j).re| ≤ M := (abs_re_le_norm _).trans (hbdImpl τ hτ i j)
    have h3 : |((round (τ i j).re : ℤ) : ℝ)| ≤ M + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub ((round (τ i j).re : ℤ) : ℝ) (τ i j).re
      rw [abs_sub_comm] at this
      linarith
    have h4 : M + 1 / 2 ≤ (N : ℝ) := by
      have := Nat.le_ceil M
      simp only [N, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    have h5 : |round (τ i j).re| ≤ N := by
      exact_mod_cast h3.trans h4
    rw [abs_le] at h5
    simp only [B]
    constructor <;> linarith
  · rw [hγ, (denEqOne_9 _ τ).1]
    have himImpl : (τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)).map im = τ.map im := by
      ext i j
      simp
    have hy : ∀ i, ε ≤ (τ i i).im := by
      intro i
      have := hlowImpl τ hτ (Pi.single i 1)
      simpa [Pi.single_apply, Matrix.mulVec, dotProduct] using this
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact hsymm.add (hB.map _)
    · rw [himImpl]
      exact (hKs hτ).2
    · intro i
      simpa using realInProof_113.trans (hy i)
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_im, intCast_im,
        add_zero]
      have : |(τ i j).im| ≤ M := (abs_im_le_norm _).trans (hbdImpl τ hτ i j)
      calc c * |(τ i j).im| ≤ c * M := mul_le_mul_of_nonneg_left this hc.le
        _ ≤ ε := hcM
        _ ≤ (τ i i).im := hy i
    · intro m
      rw [himImpl]
      have hd : ∀ i, (τ i i).im ≤ M := fun i =>
        (le_abs_self _).trans ((abs_im_le_norm _).trans (hbdImpl τ hτ i i))
      calc c * ∑ i, ((τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)) i i).im * m i ^ 2
          = c * ∑ i, (τ i i).im * m i ^ 2 := by simp
        _ ≤ c * ∑ i, M * m i ^ 2 := by
          gcongr with i
          exact hd i
        _ = c * M * ∑ i, m i ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ ε * ∑ i, m i ^ 2 := by gcongr
        _ ≤ m ⬝ᵥ τ.map im *ᵥ m := hlowImpl τ hτ m
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_re, B, Int.cast_neg,
        neg_re, intCast_re]
      rw [← sub_eq_add_neg]
      exact abs_sub_round _

private lemma isOpenMemIsCompact (τ : Pt g) (hτ : τ ∈ pNeEval g) :
    ∃ O K : Set (Pt g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ pNeEval g ∧ O ∩ pNeEval g ⊆ K := by
  obtain ⟨ε, hε, hlowImpl⟩ := sumBound_229 (K := {τ}) isCompact_singleton
    (fun σ hσ => by rw [Set.mem_singleton_iff.mp hσ]; exact hτ.2)
  set δ : ℝ := ε / (2 * (g + 1))
  have hValuationEqZeroLtIff : 0 < δ := by positivity
  have hcoord : ∀ i j, Continuous fun σ : Pt g => σ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine ⟨{σ | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ},
    {σ | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} ∩ {σ | σ.IsSymm}, ?_, ?_, ?_, ?_, ?_⟩
  · have : {σ : Pt g | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ} =
        ⋂ i, ⋂ j, (fun σ : Pt g => σ i j) ⁻¹' Metric.ball (τ i j) δ := by
      ext σ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage (hcoord i j)
  · intro i j
    simpa using hValuationEqZeroLtIff
  · refine IsCompact.inter_right ?_ ?_
    · have prodMulDistribHprod : IsCompact (Set.pi Set.univ fun i : Fin g =>
          Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) :=
        isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
      have heq : {σ : Pt g | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} =
          (Set.pi Set.univ fun i : Fin g =>
            Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) := by
        ext σ
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
      rw [heq]
      exact prodMulDistribHprod
    · exact isClosed_eq (continuous_id.matrix_transpose) continuous_id
  · rintro σ ⟨hball, hsymm⟩
    refine ⟨hsymm, posDefInProof_26 (hsymm.map im) (half_pos hε)
      (sumBound_166 hε (hlowImpl τ rfl) fun i j => ?_)⟩
    have h := hball i j
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    simp only [Matrix.map_apply, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  · rintro σ ⟨hball, hσ⟩
    exact ⟨fun i j => Metric.ball_subset_closedBall (hball i j), hσ.1⟩

theorem fromBlocksHc : SubmoduleCondition_9 := fun _ =>
  ⟨fun B hB => ⟨⟨fromBlocksInProof_5 B, fromBlocksMemSymplecticGroup_3 hB⟩, denEqOne_9 B⟩,
    fun _ _ _ hc' hle h => mulLeMulOfNonnegRightAbsNonneg hc' hle h,
    fun c R hc => isCompactBound c R hc,
    fun K hKs hK => arithmeticActionPos K hKs hK,
    fun τ hτ => isOpenMemIsCompact τ hτ⟩

end SiegelModularVarieties
