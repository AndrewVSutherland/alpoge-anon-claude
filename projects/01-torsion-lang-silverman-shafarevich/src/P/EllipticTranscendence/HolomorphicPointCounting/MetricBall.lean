import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.CardSigmaCardFin
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.HiiLogExp
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleMemInf
import P.EllipticTranscendence.HolomorphicPointCounting.SigHss
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleSubSelf
import P.EllipticTranscendence.HolomorphicPointCounting.SigErase
import P.EllipticTranscendence.HolomorphicPointCounting.PowBound
import P.EllipticTranscendence.HolomorphicPointCounting.UnivLeCard
import P.EllipticTranscendence.HolomorphicPointCounting.SigBallSubsetBall

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

open Metric

set_option maxHeartbeats 400000 in
theorem ballBound_10 (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (naturalInProof_46 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ), DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball naturalInProof_46 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η (ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have algebraMapInProof_146 := sigPosInProof μ
  have hσ2 := sigBound μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set ZcImpl : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set CutOutInWeightContainsSpecial : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set Bc : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set LatticeSubmoduleCondition : ℝ := 100 / sig μ ^ 2 with hAevalGtElim
  have hByIdentity_667 : 1 ≤ ZcImpl := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have hValueNonneg_111 : 0 ≤ CutOutInWeightContainsSpecial := by positivity
  have hValueNonneg_82 : 0 ≤ Bc := by positivity
  have hAevalDistinct_13 : 0 ≤ LatticeSubmoduleCondition := by positivity
  refine ⟨ZcImpl * (1 + CutOutInWeightContainsSpecial + Bc * LatticeSubmoduleCondition), ?_⟩
  intro ι _ J _ c naturalInProof_46 ρ r η hp hm hρ hNormLeX hnz hr hr4 hη hLe_72
  have hθ : 0 < aevalIdentity_4 μ κ := aevalIdentityPos μ κ hκ
  have hOneLeExp : aevalIdentity_4 μ κ ≤ 1 / (16 * κ) := logHeightLeBound μ κ hκ
  have hAevalIdentityBound : aevalIdentity_4 μ κ ≤ 1 / 16 := hOneLeExp.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := aevalIdentity_4 μ κ with eNNRealOfReal_14
  have hX := oneLeLog_21 hη hLe_72
  have hR := powBoundInProof_582 hr hr4
  set X := Real.log (1 / η) with hAlgebraMapEqEval
  set R2Impl := r⁻¹ ^ 2 with hR2Impl
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0
  have hBallMembership_12 : ∀ a α, P a α → ∀ ζ ∈ ball naturalInProof_46 (θ * ρ), DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (hNormLeX a α).resolve_left h
  have hzeroImpl : ∀ a α, ¬ P a α → ∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have hsub3 : ball naturalInProof_46 (θ * ρ) ⊆ ball naturalInProof_46 (3 * ρ) := ball_subset_ball (by nlinarith)
  have hBallEqBallSubsetBall_4 : ball naturalInProof_46 (θ * ρ / 2) ⊆ ball naturalInProof_46 (θ * ρ) := ball_subset_ball (by nlinarith)
  have sigInProof_9 : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨NumberFieldDifferentiableOnCondition, hZMembership_6, hZMembership_7, hCardEqPow_2, hZMemBall⟩ := zMembership_20 c P μ κ ρ naturalInProof_46 hρ
    (fun a α h => hBallMembership_12 a α h naturalInProof_46 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have hCardEqBy_132 : (NumberFieldDifferentiableOnCondition.card : ℝ) ≤ ZcImpl := by
    refine hCardEqPow_2.trans ?_
    rw [hZc]
    nlinarith
  have hNeInProof : NumberFieldDifferentiableOnCondition.Nonempty := ⟨naturalInProof_46, hZMembership_6⟩
  choose isOpenMemTarget hNormEqBy_25 hNormBound_6 using fun u : ℂ => NumberFieldDifferentiableOnCondition.exists_min_image (fun z => ‖u - z‖) hNeInProof
  have hdd : ∀ u ∈ ball naturalInProof_46 (θ * ρ / 2), u ∉ NumberFieldDifferentiableOnCondition →
      0 < ‖u - isOpenMemTarget u‖ ∧ ‖u - isOpenMemTarget u‖ < θ * ρ / 2 := by
    intro u hu hZImpl
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => hZImpl (h ▸ hNormEqBy_25 u)), ?_⟩
    refine lt_of_le_of_lt (hNormBound_6 u naturalInProof_46 hZMembership_6) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have frameInProof_29 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have hL1Impl : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have hEvalEqNorm : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let bbImpl : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖sigInProof_2 (c a) (P a) l ζ‖
  let TwoFamGenSymData : ℂ → Prop := fun u => ∀ a, ValuationCondition (bbImpl (isOpenMemTarget u) a) Nf L (Real.log ‖u - isOpenMemTarget u‖)
  let Flat : Set ℂ := {u | u ∈ ball naturalInProof_46 (θ * ρ / 2) ∧ u ∉ NumberFieldDifferentiableOnCondition ∧ 4 * κ * ‖u - isOpenMemTarget u‖ ≤ η * ρ ∧ TwoFamGenSymData u}
  let Shell : Set ℂ :=
    {u | u ∈ ball naturalInProof_46 (θ * ρ / 2) ∧ u ∉ NumberFieldDifferentiableOnCondition ∧ ¬ (4 * κ * ‖u - isOpenMemTarget u‖ ≤ η * ρ ∧ TwoFamGenSymData u)}
  have hcov : ball naturalInProof_46 (θ * ρ / 2) ⊆ ((↑NumberFieldDifferentiableOnCondition : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases hZImpl : u ∈ NumberFieldDifferentiableOnCondition
    · exact Or.inl (Or.inl hZImpl)
    by_cases hF : 4 * κ * ‖u - isOpenMemTarget u‖ ≤ η * ρ ∧ TwoFamGenSymData u
    · exact Or.inl (Or.inr ⟨hu, hZImpl, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, hZImpl, hF⟩
  have matrixInProof_81 : MvPolynomialSubmoduleSubgroupData c r η (↑NumberFieldDifferentiableOnCondition : Set ℂ) ZcImpl := by
    refine cardEquivFin_3 c r η (K := NumberFieldDifferentiableOnCondition) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact hCardEqBy_132
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : ValuationCondition (bbImpl (isOpenMemTarget u) a) Nf L (Real.log ‖u - isOpenMemTarget u‖) then Classical.choose h else 0
  have hflatImpl : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - isOpenMemTarget u) ^ (kf u a : ℕ) • sigInProof_2 (c a) (P a) (kf u a) (isOpenMemTarget u)‖ ≤
        η * (‖sigInProof_2 (c a) (P a) (kf u a) (isOpenMemTarget u)‖ * ‖u - isOpenMemTarget u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖sigInProof_2 (c a) (P a) (kf u a) (isOpenMemTarget u)‖ := by
    rintro u ⟨hu, hZImpl, hNormLeMul_2, hG⟩ a
    obtain ⟨hd0Impl, hFinrankIdentity_4⟩ := hdd u hu hZImpl
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖sigInProof_2 (c a) (P a) l (isOpenMemTarget u)‖ * ‖u - isOpenMemTarget u‖ ^ (l : ℕ) ≤
          ‖sigInProof_2 (c a) (P a) (kf u a) (isOpenMemTarget u)‖ * ‖u - isOpenMemTarget u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [bbImpl, Nf, expEqPow_5 _ hd0Impl] at this
      exact this
    have valuationAlgebraMap_5 := hZMembership_7 _ (hNormEqBy_25 u)
    have hNormBound_5 : ‖u - isOpenMemTarget u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨normBoundInProof_65 (c a) (P a) μ κ ρ L η (isOpenMemTarget u) u (kf u a) hρ hη hL1Impl hLμ hd0Impl hNormBound_5 hNormLeMul_2 hκ
      (fun α hP => hBallMembership_12 a α hP (isOpenMemTarget u) valuationAlgebraMap_5)
      (fun α hP => hzeroImpl a α hP u (hsub3 (hBallEqBallSubsetBall_4 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := sigInProof_9 a
    obtain ⟨-, -, analyticAtInProof, hAlgebraMapNeZero, hne0, -⟩ := hBallMembership_12 a α hP (isOpenMemTarget u) valuationAlgebraMap_5
    have hT0Impl : 0 < ‖sigInProof_2 (c a) (P a) analyticAtInProof (isOpenMemTarget u)‖ := by
      refine norm_pos_iff.2 fun h => hne0 ?_
      rw [← sigIdentity_6 (c a) (P a) analyticAtInProof (isOpenMemTarget u) α hP, h]
      rfl
    by_cases hlk : (⟨analyticAtInProof, Nat.lt_succ_of_le hAlgebraMapNeZero⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact hT0Impl
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖sigInProof_2 (c a) (P a) analyticAtInProof (isOpenMemTarget u)‖ * ‖u - isOpenMemTarget u‖ ^ analyticAtInProof := by positivity
      by_contra hT
      have : ‖sigInProof_2 (c a) (P a) (kf u a) (isOpenMemTarget u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : MvPolynomialSubmoduleSubgroupData c r η Flat (ZcImpl * CutOutInWeightContainsSpecial * 1) := by
    refine cardSigmaCardFin c r η Flat (fun u => (isOpenMemTarget u, kf u)) (NumberFieldDifferentiableOnCondition ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨hNormEqBy_25 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul hCardEqBy_132 _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply memIUnion_2
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (isOpenMemTarget u, kf u) = (ζ, k)} with he | ⟨u1, hu1, hEqEmptyOrNonemptyFlat⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at hEqEmptyOrNonemptyFlat
    let T : ∀ a, J a → ℂ := fun a => sigInProof_2 (c a) (P a) (k a) ζ
    have hLtOfLtOfLeIdentity : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (hflatImpl u1 hu1 a).2
      rw [hEqEmptyOrNonemptyFlat.1, hEqEmptyOrNonemptyFlat.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hLtOfLtOfLeIdentity a),
        inv_mul_cancel₀ (hLtOfLtOfLeIdentity a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hLtOfLtOfLeIdentity a),
        inv_mul_cancel₀ (hLtOfLtOfLeIdentity a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (hflatImpl u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨hd0Impl, -⟩ := hdd u huF.1 huF.2.1
      rw [huf.1] at hd0Impl
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hd0Impl)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hLtOfLtOfLeIdentity a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hLtOfLtOfLeIdentity a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos hd0Impl _) (hLtOfLtOfLeIdentity a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose cenImpl hcen using fun (ζ : ℂ) (a : ι) =>
    hiiInProof (Fin (μ + 1)) (bbImpl ζ a) Nf L (fun i => norm_nonneg _) hEvalEqNorm (by linarith)
  obtain ⟨expSymElim, hI0, hIdealEqMemNonZeroDivisorsOfNeZero⟩ := sMembership_7 (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) hLogIdentity_3
  choose finiteSet_10 hIj cardInProof_153 using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    sMembership_7 (Real.log 2) (cenImpl ζ x.1 x.2 - Real.log L) (cenImpl ζ x.1 x.2 + Real.log L) hLogIdentity_3
  let univBiUnion_5 : ℂ → Finset ℤ := fun ζ => expSymElim ∪ Finset.univ.biUnion (finiteSet_10 ζ)
  have hCardEqBy_122 : ∀ ζ, ((univBiUnion_5 ζ).card : ℝ) ≤ Bc * X := by
    intro ζ
    have hA := maxLeLog_4 θ κ ρ η hκ hθ hOneLeExp hρ hη hX
    have hB : ∀ x, ((finiteSet_10 ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (hIj ζ x).trans (maxLeLog_2 μ η L _ hη hL1Impl hL hX)
    have h := univLeCard_12 expSymElim (finiteSet_10 ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have h8Impl : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h9Impl := mul_le_mul_of_nonneg_right hcard h8Impl
    show ((expSymElim ∪ Finset.univ.biUnion (finiteSet_10 ζ)).card : ℝ) ≤ Bc * X
    rw [hBc]
    nlinarith
  let dualInProof_2 : ℂ → ℂ × ℤ := fun u => (isOpenMemTarget u, ⌊Real.log ‖u - isOpenMemTarget u‖ / Real.log 2⌋)
  have cS : MvPolynomialSubmoduleSubgroupData c r η Shell (ZcImpl * (Bc * X) * (100 / sig μ ^ 2 * R2Impl)) := by
    refine cardSigmaCardFin c r η Shell dualInProof_2 (NumberFieldDifferentiableOnCondition.biUnion fun ζ => (univBiUnion_5 ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, hZImpl, hnot⟩
      obtain ⟨hd0Impl, hFinrankIdentity_4⟩ := hdd u hu hZImpl
      refine Finset.mem_biUnion.2 ⟨isOpenMemTarget u, hNormEqBy_25 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - isOpenMemTarget u‖ ≤ η * ρ
      · have hG : ¬ TwoFamGenSymData u := fun hG => hnot ⟨hA, hG⟩
        simp only [TwoFamGenSymData, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := hcen (isOpenMemTarget u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          cardInProof_153 (isOpenMemTarget u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have hValueNonneg_22 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (hIdealEqMemNonZeroDivisorsOfNeZero _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log hd0Impl hFinrankIdentity_4.le
    · have h1 : (NumberFieldDifferentiableOnCondition.biUnion fun ζ => (univBiUnion_5 ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ NumberFieldDifferentiableOnCondition, (univBiUnion_5 ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((NumberFieldDifferentiableOnCondition.biUnion fun ζ => (univBiUnion_5 ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ NumberFieldDifferentiableOnCondition, ((univBiUnion_5 ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => hCardEqBy_122 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCardEqBy_132 (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine sigInProof_5 c P μ κ ρ r η (Real.exp (ν * Real.log 2)) naturalInProof_46 ζ NumberFieldDifferentiableOnCondition isOpenMemTarget _ hρ hθ hAevalIdentityBound hr
        hr4 hη (Real.exp_pos _) hBallMembership_12 hzeroImpl sigInProof_9 hZMemBall hNormBound_6 ?_
      rintro u ⟨⟨hu, hZImpl, -⟩, huf⟩
      simp only [dualInProof_2, Prod.mk.injEq] at huf
      obtain ⟨hd0Impl, hFinrankIdentity_4⟩ := hdd u hu hZImpl
      have h1 := Int.floor_le (Real.log ‖u - isOpenMemTarget u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - isOpenMemTarget u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 hd0Impl hFinrankIdentity_4
      rw [le_div_iff₀ hLogIdentity_3] at h1
      rw [div_lt_iff₀ hLogIdentity_3] at h2
      refine ⟨hu, huf.1, ?_, ?_, hFinrankIdentity_4⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log hd0Impl
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log hd0Impl).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have hallImpl := hmHc c r η (hmHc c r η matrixInProof_81 cF) cS
  refine memIUnion c r η hallImpl hcov ?_
  have commuteInProof_57 : 1 ≤ R2Impl * X := by nlinarith
  have e1 : ZcImpl + ZcImpl * CutOutInWeightContainsSpecial * 1 + ZcImpl * (Bc * X) * (100 / sig μ ^ 2 * R2Impl) =
      ZcImpl * (1 + CutOutInWeightContainsSpecial) + ZcImpl * Bc * LatticeSubmoduleCondition * (R2Impl * X) := by
    rw [hAevalGtElim]
    ring
  rw [e1]
  have h1 : ZcImpl * (1 + CutOutInWeightContainsSpecial) ≤ ZcImpl * (1 + CutOutInWeightContainsSpecial) * (R2Impl * X) :=
    le_mul_of_one_le_right (by positivity) commuteInProof_57
  calc _ ≤ ZcImpl * (1 + CutOutInWeightContainsSpecial) * (R2Impl * X) + ZcImpl * Bc * LatticeSubmoduleCondition * (R2Impl * X) := by linarith
    _ = ZcImpl * (1 + CutOutInWeightContainsSpecial + Bc * LatticeSubmoduleCondition) * R2Impl * X := by ring

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

namespace JInvariantUnlikelyIntersections.A

open Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

theorem metricBall_2 : JInvariantUnlikelyIntersections.A.CardBallCondition := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact ballBound_10 μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c naturalInProof_46 ρ r η hp hm hρ hNormLeX hnz hr hr4 hη hLe_72
  have hX := oneLeLog_21 hη hLe_72
  have hR := powBoundInProof_582 hr hr4
  by_cases hθ : 0 < aevalIdentity_4 μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases hNormLeX a α with h | h
      · exact hc (h z hz)
      · exact hκ (h naturalInProof_46 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have hclImpl : FrameTopSideSideData c r η (ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine memIUnion c r η (memIUnion_2 c r η (Or.inl hclImpl)) le_rfl ?_
    nlinarith
  · have he : ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have hIcoMembership := not_lt.1 hθ
      nlinarith
    rw [he]
    refine memIUnion c r η (emptySubset c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end JInvariantUnlikelyIntersections.A
