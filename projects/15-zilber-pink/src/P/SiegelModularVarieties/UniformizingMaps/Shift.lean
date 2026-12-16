import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.CastAddSym
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

theorem mvPolynomialEqAdjoin {S : subalgebraInProof_3 r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : subalgebraInProof_3 r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem symEqDistBound (c : ℂ) : sym (isTranscendenceBasisEqTrdeg (distBound_6 g (1 : Pt r))) = distBound_6 g 1 ∧ c • distBound_6 g (1 : Pt r) = distBound_6 g (c • 1) := by
  constructor
  · exact symIdentity_2 ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [distBound_6, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (maxLeMaxRightMap : MorGtIsSymmCondition) {β : ℂ → submoduleInProof_9 (g + r)} (hβ : AnalyticOnNhd ℂ β HsInProof) (hm : ∀ u ∈ HsInProof, sym (β u) ∈ detEqUniv g r) {C : ℝ}
    (hC : ∀ u ∈ HsInProof, ∀ i j, |(ssImpl (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : submoduleInProof_9 (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) HsInProof ∧ ∀ u ∈ HsInProof, β u + (N * (u + I)) • w ∈ submoduleInProof_11 (g + r) ∧
        rankLeMinpoly (sym (β u + (N * (u + I)) • w)) = rankLeMinpoly (sym (β u)) ∧ morGt (sym (β u + (N * (u + I)) • w)) = morGt (sym (β u)) := by
  refine ⟨r * C + 1, isTranscendenceBasisEqTrdeg (distBound_6 g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (maxLeMaxRightMap g r).1 _ (hm u hu)
  rw [submoduleInProof_11, Set.mem_setOf_eq, symIdentity_22, (symEqDistBound 0).1, (symEqDistBound _).2, a2]
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 _ (hm u hu).2 (morGt (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((maxLeMaxRightMap g r).1 _ b1Impl).2.2.1.2 ?_, b2Impl, b3Impl⟩
  have h0 : 0 < u.im := hu
  rw [b4Impl]
  convert mvPolynomialEqAdjoin (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem valueNonneg_23 {u : ℂ} (hu : u ∈ HsInProof) : 0 ≤ zilberPinkHeightsIdentity u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem aIdentity_122 {a a' : matrixSymplecticGroup g ℚ} {b b' : subringInProof_9 g r ℚ} {c c' : subalgebraInProof_3 r ℚ} (h : mulMembership a b c = mulMembership a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (e3Impl g r) (e3Impl g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem isSymmInProof_2 (p q : subringInProof_9 g r ℝ) : (bkImpl p q).IsSymm := by
  unfold Matrix.IsSymm bkImpl
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem subringSubalgebra_4 : MvPolynomialSymCondition_2 := by
  intro l2Impl prodEqMul maxLeMaxRightMap j2Impl k3 pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ), γ₀.1 = coeffMembership γ.1.1 ∧ c.IsSymm ∧
      derivationInProof γ.1.1 = mulMembership (castMatrix ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (prodEqMul g r).2.2.1 γ.1 (H.baseVarInProof_4 _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((prodEqMul g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(aIdentity_122 (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 e3Impl using ex
  have sp : ∀ γ : submoduleAddSubmonoid g, castMatrix ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((l2Impl g).2.1 γ).1
  have mu := fun γ δ : Γ => aIdentity_122 ((e3Impl (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (e3Impl γ) (e3Impl δ)).trans ((((prodEqMul g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : submoduleInProof_9 (g + r), sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym y))) = rankLeMinpoly (sym y) := fun y => symIdentity_2 (symIsSymm y)
  have law : ∀ γ : Γ, ∀ p ∈ S, rankLeMinpoly (sym (submoduleInProof_13 γ.1 p.2.1)) = arithmeticActionImpl (π γ).1 (rankLeMinpoly (sym p.2.1)) ∧
      morGt (sym (submoduleInProof_13 γ.1 p.2.1)) = castMatrix ℝ (π γ) * morGt (sym p.2.1) + matrixInProof_4 (b γ) ∧ ssImpl (sym (submoduleInProof_13 γ.1 p.2.1)) = ssImpl (sym p.2.1) +
        matrixInProof_12 (matrixInProof_4 (c γ) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b γ)) (castMatrix ℝ (π γ) * morGt (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (maxLeMaxRightMap g r).1 _ hm
    have a2 := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly _) hm.2 (morGt (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← e3Impl, show toR (castMatrix ℚ (π γ)) = castMatrix ℝ (π γ) by ext i j; simp [toR, castMatrix]] at a2
    rw [((j2Impl _ _).2 _ ((H.evalEqFderiv.mem p hp).2 _ γ.2)).2.1, (l2Impl _).1, a2, (l2Impl g).1]
    obtain ⟨-, b2Impl, b3Impl, b4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 _ (((l2Impl g).2.2.2 _ (sp (π γ))).2 (rankLeMinpoly _) hm.2).1
      (castMatrix ℝ (π γ) * morGt (sym p.2.1) + matrixInProof_4 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((isSymmInProof_2 (matrixInProof_4 (b γ)) (castMatrix ℝ (π γ) * morGt (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨b2Impl, b3Impl, b4Impl⟩
  refine ⟨{ pr := fun y => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            analyticAtGtPolynomial := fun p hp => ⟨analyticAtGtSym_3 _, show sym _ ∈ pNeEval g from (hc _).symm ▸ (H.mem p hp).2⟩
            zMod_5 := fun γ p hp => congrArg isTranscendenceBasisEqTrdeg ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => morGt (sym y)
            s₁ := fun y => (ssImpl (sym y)).map re
            s₂ := fun y => (ssImpl (sym y)).map im
            b := b
            c := c
            castGtDistinct := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            matrixEqFinitePlace := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, e3Impl γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have a4Impl := ((maxLeMaxRightMap g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, a4Impl.map re, a4Impl.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, matrixInProof_12, Matrix.add_apply (ssImpl _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [castAddNatAdd, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.matrixEqFinitePlace β hβ
    obtain ⟨N, w, a1, a2⟩ := shift maxLeMaxRightMap (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.analyticAtGtPolynomial u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := k3 _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [matrixCardIdentity, castAddNatAdd, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (valueNonneg_23 hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
