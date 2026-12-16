import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.IsClosedLe
import P.EllipticTranscendence.HolomorphicPointCounting.ValuationConditionInsertUniv
import P.EllipticTranscendence.HolomorphicPointCounting.HiiLogExp
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleSubSelf
import P.EllipticTranscendence.HolomorphicPointCounting.HheadLiftIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

open Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

theorem logBound_85 (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (hValueNonneg_21 : 0 < η) (hOneBound_22 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ hValueNonneg_21]; linarith
  have hDivLeDivOfNonnegRightIdentity : Y / η = Y * (1 / η) := by ring
  have h8Impl : 4 * Y ≤ Y / η := by rw [hDivLeDivOfNonnegRightIdentity]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [hDivLeDivOfNonnegRightIdentity]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hL1Impl : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ hValueNonneg_21]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg hL1Impl, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [hDivLeDivOfNonnegRightIdentity]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem sumEqNcard {D C1 MatrixCastCondition E ℓ R2Impl Λ lL naturalInProof_2 logLePow_5 ZcImpl zeroLocusGt c2 BinaryPolynomialImpl CutOutInWeightContainsSpecial intermediateFieldAlgebraicClosure G : ℝ} (hD : 0 ≤ D) (hR2Impl : 0 ≤ R2Impl)
    (hValueNonneg_23 : 0 ≤ Λ) (hMulBound_48 : Λ ≤ D * R2Impl * ℓ) (hLe_53 : 2 ≤ ℓ) (hAddNonneg_4 : 0 ≤ C1 + 1) (hLLNonneg : 0 ≤ lL)
    (hAlgebraMapEqLL : lL ≤ C1 * ℓ) (hc2Impl : c2 ≤ BinaryPolynomialImpl) (hC2Nonneg : 0 ≤ c2) (hcz : zeroLocusGt = ZcImpl) (isNilpotentInProof_22 : ZcImpl ≤ MatrixCastCondition)
    (hZ0 : 0 ≤ ZcImpl) (hKpImpl : CutOutInWeightContainsSpecial ≤ intermediateFieldAlgebraicClosure) (hValueNonneg_111 : 0 ≤ CutOutInWeightContainsSpecial) (hG : G ≤ E * R2Impl) (hG0Impl : 0 ≤ G)
    (hHahnSeriesIdentity : naturalInProof_2 / logLePow_5 + 2 ≤ 3 * ℓ) (hY0Impl : 0 ≤ naturalInProof_2 / logLePow_5 + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + zeroLocusGt * (4 * Λ) +
      ZcImpl * (naturalInProof_2 / logLePow_5 + 2) * CutOutInWeightContainsSpecial * G ≤
      ((C1 + 1) * D + BinaryPolynomialImpl * (C1 + 1) * D + 2 * MatrixCastCondition * D + 2 * MatrixCastCondition * intermediateFieldAlgebraicClosure * E) * R2Impl * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have hLogEqDivLeSelf_2 : lL / Real.pi ≤ lL := div_le_self hLLNonneg (by linarith)
  have hLogIdentity_236 : lL / (2 * Real.pi) ≤ lL := div_le_self hLLNonneg (by linarith)
  have hPiGtThree : 0 ≤ MatrixCastCondition := hZ0.trans isNilpotentInProof_22
  have hRMembership : 0 ≤ D * R2Impl := mul_nonneg hD hR2Impl
  have hClosureMembership : 0 ≤ (C1 + 1) * ℓ := mul_nonneg hAddNonneg_4 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * R2Impl * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg hLLNonneg (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * R2Impl * ℓ) := mul_le_mul hm1 hMulBound_48 hValueNonneg_23 hClosureMembership
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ BinaryPolynomialImpl * (C1 + 1) * D * R2Impl * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * R2Impl * ℓ) := mul_le_mul hm hMulBound_48 hValueNonneg_23 hClosureMembership
    calc _ ≤ BinaryPolynomialImpl * (((C1 + 1) * ℓ) * (D * R2Impl * ℓ)) :=
          mul_le_mul hc2Impl this (by positivity) (hC2Nonneg.trans hc2Impl)
      _ = _ := by ring
  have t3Impl : zeroLocusGt * (4 * Λ) ≤ 2 * MatrixCastCondition * D * R2Impl * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * R2Impl * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 hRMembership
      nlinarith
    calc _ ≤ MatrixCastCondition * (2 * (D * R2Impl * ℓ ^ 2)) := mul_le_mul isNilpotentInProof_22 this (by positivity) hPiGtThree
      _ = _ := by ring
  have univPiFinset : ZcImpl * (naturalInProof_2 / logLePow_5 + 2) * CutOutInWeightContainsSpecial * G ≤ 2 * MatrixCastCondition * intermediateFieldAlgebraicClosure * E * R2Impl * ℓ ^ 2 := by
    have hLtOfLeOfNeIdentity : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ MatrixCastCondition * (2 * ℓ ^ 2) * intermediateFieldAlgebraicClosure * (E * R2Impl) := by
          refine mul_le_mul ?_ hG hG0Impl (mul_nonneg (mul_nonneg hPiGtThree (by positivity)) (hValueNonneg_111.trans hKpImpl))
          refine mul_le_mul ?_ hKpImpl hValueNonneg_111 (mul_nonneg hPiGtThree (by positivity))
          exact mul_le_mul isNilpotentInProof_22 (hHahnSeriesIdentity.trans hLtOfLeOfNeIdentity) hY0Impl hPiGtThree
      _ = _ := by ring
  have : ((C1 + 1) * D + BinaryPolynomialImpl * (C1 + 1) * D + 2 * MatrixCastCondition * D + 2 * MatrixCastCondition * intermediateFieldAlgebraicClosure * E) * R2Impl * ℓ ^ 2 =
      (C1 + 1) * D * R2Impl * ℓ ^ 2 + BinaryPolynomialImpl * (C1 + 1) * D * R2Impl * ℓ ^ 2 + 2 * MatrixCastCondition * D * R2Impl * ℓ ^ 2 +
        2 * MatrixCastCondition * intermediateFieldAlgebraicClosure * E * R2Impl * ℓ ^ 2 := by ring
  linarith

end JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

namespace JInvariantUnlikelyIntersections.A

open Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

set_option maxHeartbeats 400000 in
theorem maxLeMaxLeft_4 (h6Impl : CardBallCondition) (h7 : DifferentiableOnBallCondition_5) : DifferentiableOnBallCondition_8 := by
  intro N δ g m p hg
  classical
  obtain ⟨K, TorsionValuationSubringCondition, evalEvalInProof_14, hT⟩ := hheadLiftIdentity N δ g hg
  obtain ⟨D, hD, hDistGtToNNReal⟩ := interLeMax h6Impl h7 N δ g m p hg
  set A : ℝ := max 4 ((TorsionValuationSubringCondition + K) * m * (δ + 1) * 2 ^ δ) with hAEqAdd
  have frameInProof_4 : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with hcomapImpl
  set MatrixCastCondition : ℝ := 1 + p * m * (K + 1) * δ with complexInProof_15
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * MatrixCastCondition * D + 2 * MatrixCastCondition * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι hJImpl hc hNeInProof hr0 hr1 hValueNonneg_21 hOneBound_22 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with hLdef
  obtain ⟨hLe_53, hLogBoundFrame_4, hMulIdentity_66, hLogBoundFrame_5, hLLNonneg, hAlgebraMapEqLL⟩ := logBound_85 Y η A δ hY hValueNonneg_21 hOneBound_22 frameInProof_4
  set ℓ := Real.log (Y / η) with contDiffAtInProof_19
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hLBound_2 : η * L = A * (Y + 2) ^ (2 * δ) := by rw [hLdef]; field_simp
  have frameInProof_5 : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [hLdef, le_div_iff₀ hValueNonneg_21]
    linarith
  have rootsInProof_5 : (TorsionValuationSubringCondition + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [hLBound_2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, iteratedDerivEqIteratedFDeriv_2 K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, hNeInProof⟩ := hNeInProof a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := insertUnivCard submoduleSubSelf g c w r η L TorsionValuationSubringCondition Y m hr0 hValueNonneg_21.le frameInProof_5 evalEvalInProof_14 (by linarith) hJImpl rootsInProof_5
    (fun a α => (hT (w a α)).1) hne' hc
  have hb0Impl : ∀ a l, 0 ≤ rootsInProof_2 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (rootsInProof K) := fun x y h => Fin.ext (by simpa [rootsInProof] using h)
  have hA2 := fun a => hiiInProof (Fin (K + 1)) (rootsInProof_2 K g w a) (rootsInProof K) L (hb0Impl a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, MvPolynomialSubmoduleSubgroupData c r η (U t) M) →
      MvPolynomialSubmoduleSubgroupData c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := cardSigmaCardFin_2 ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine memIUnion c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have hPiGtThree_2 := hDistGtToNNReal ι J c w r η hι hJImpl hc hNeInProof hr0 hr1 hValueNonneg_21 hOneBound_22
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := hPiGtThree_2 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => memIUnion c r η (hPiGtThree_2 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg hLLNonneg hπ.le)]))
  have h3 := hfin {z // z ∈ insertUniv K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => memIUnion c r η (hPiGtThree_2 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have hallImpl := hmHc c r η (hmHc c r η (hmHc c r η h1 h2) h3) hH
  refine memIUnion c r η hallImpl ?_ ?_
  ·
    rintro u ⟨hR, hYLePow⟩
    have him1 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖eeImpl u‖ ≤ 1
    · by_cases hg' : ∀ a, ValuationCondition (rootsInProof_2 K g w a) (rootsInProof K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ insertUniv K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, hYLePow, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, hzZ, hz1Impl⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, hzZ⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [normEqExp] at hq
      have differentiableOnEqExp := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at differentiableOnEqExp
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have hR2Impl : 0 ≤ r⁻¹ ^ 2 := by positivity
    have hMulBound_48 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left hMulIdentity_66 (by positivity)
    have hValueNonneg_23 : 0 ≤ Λ := by rw [hΛ]; positivity
    have hLogEqDivLeSelf_2 : Real.log L / Real.pi ≤ Real.log L := div_le_self hLLNonneg (by linarith [Real.pi_gt_three])
    have hLogIdentity_236 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self hLLNonneg (by linarith [Real.pi_gt_three])
    have isNilpotentInProof_22 : ((insertUniv K g w).card : ℝ) ≤ MatrixCastCondition := by
      have hn : (insertUniv K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold insertUniv
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (submoduleBinaryPolynomial K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (natDegreeBound_12 _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hJImpl a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [complexInProof_15]
      exact_mod_cast hn
    have hZ0 : (0 : ℝ) ≤ (insertUniv K g w).card := by positivity
    have hPiGtThree : 0 ≤ MatrixCastCondition := hZ0.trans isNilpotentInProof_22
    have hc2Impl : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have hKpImpl : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have hAevalIdentity_20 : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have hLogIdentity_3 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hHahnSeriesIdentity : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have memComplSingletonIff_2 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hLogIdentity_3 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hAddNonneg_4 : 0 ≤ C1 + 1 := by rw [hcomapImpl]; linarith [frameInProof_4, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact sumEqNcard hD hR2Impl hValueNonneg_23 hMulBound_48 hLe_53 hAddNonneg_4 hLLNonneg hAlgebraMapEqLL hc2Impl (by positivity) (by rw [Fintype.card_coe]) isNilpotentInProof_22
      hZ0 hKpImpl (by positivity) hAevalIdentity_20 (by positivity) hHahnSeriesIdentity
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end JInvariantUnlikelyIntersections.A
