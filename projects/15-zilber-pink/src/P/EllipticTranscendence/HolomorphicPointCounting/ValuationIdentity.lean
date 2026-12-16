import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.CountableAlgebraicNumbers
import P.EllipticTranscendence.HolomorphicPointCounting.CardSigmaCardFin
import P.EllipticTranscendence.HolomorphicPointCounting.BallCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem cardBound_156 (idealMvPolynomial : ℕ) : Fintype.card (CardCarrier_4 idealMvPolynomial) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem cardLeAntidiagonalTuple (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (AntidiagonalTupleCarrier J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem logPos_16 (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (existsCongr : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have h8Impl : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hL1Impl : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem valuationIdentity_6 (P : cardCharZero n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (idealMvPolynomial : ℕ) (Q : CardCarrier_4 idealMvPolynomial → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : CardCarrier_4 idealMvPolynomial, ∃ α ∈ antidiagonalTupleFilter J'.1 d, Q J' α ≠ 0) →
      ∀ (subringMvPolynomial : Finset ℂ) (T r η : ℝ), (subringMvPolynomial : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ subringMvPolynomial, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ Cc * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ subringMvPolynomial, ∃ j, u ∈ W j) ∧
        ∀ j, FrameTopSideSideData (countableAlgebraicNumbers P d Q) r η (W j ∩ subringMvPolynomial) ∨ ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, hC0Impl⟩ := JInvariantUnlikelyIntersections.A.metricBall_3 (modularFormCard S₀ E) (equivFinInProof P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiableOnEquivFin P S₀ E)
  obtain ⟨C1, hcomapImpl⟩ := JInvariantUnlikelyIntersections.A.metricBall_4 (modularFormCard S₀ E) (n * E) (equivFinInProof P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiableOnEquivFin P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro idealMvPolynomial Q hdegImpl hNeInProof subringMvPolynomial T r η hAddIdentity_10 hT hr hr' hη existsCongr hcaseImpl
  have hp := cardBound_156 idealMvPolynomial
  have hm : ∀ J' : CardCarrier_4 idealMvPolynomial, Fintype.card (AntidiagonalTupleCarrier J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => cardLeAntidiagonalTuple J'.1 d
  obtain ⟨hL0Impl, hL⟩ := logPos_16 T η hT hη existsCongr
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have hM0Impl : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have hMaxEqLeMaxRight_2 : 0 ≤ max C0 0 := le_max_right _ _
  have realInProof_76 : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases hcaseImpl with h0 | hlowImpl
  ·
    let addBound_2 : (J' : CardCarrier_4 idealMvPolynomial) → ℂ → AntidiagonalTupleCarrier J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, countableAlgebraicNumbers P d Q J' u = addBound_2 J' (eeImpl u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (eeImpl u)) := by
        funext s
        simp [cardCharZero.β, h0 s.1 s.2]
      simp only [countableAlgebraicNumbers, addBound_2, hf]
    choose w hw using fun (J' : CardCarrier_4 idealMvPolynomial) (α : AntidiagonalTupleCarrier J'.1 d) => mvPolynomialEqEquivFin P S₀ E (Q J' α.1) (hdegImpl J' α.1)
    have hnz : ∀ J' : CardCarrier_4 idealMvPolynomial, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, addBound_2 J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hNeInProof J'
      obtain ⟨u, hu, hvImpl⟩ := mvPolynomialNeZero_26 P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, eeImpl u, ballMembership_7 hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact hvImpl
    obtain ⟨m, W, hmN, hcov, hW⟩ := hC0Impl (CardCarrier_4 idealMvPolynomial) (fun J' => AntidiagonalTupleCarrier J'.1 d) addBound_2 w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη existsCongr
    refine ⟨m, fun j => eeImpl ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (closedBallMembership_3 (hAddIdentity_10 hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ eeImpl, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (subringMvPolynomial.filter (fun u => u ∈ eeImpl ⁻¹' W j)).card ≤ 3 := by
          apply cardBound_197
          · intro u hu
            exact hAddIdentity_10 (Finset.mem_filter.1 hu).1
          · intro u hu v hvImpl
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hvImpl).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : CardCarrier_4 idealMvPolynomial) (α : AntidiagonalTupleCarrier J'.1 d) => mvPolynomialEqEquivFin_2 P S₀ E (Q J' α.1) (hdegImpl J' α.1)
    have hnz : ∀ J' : CardCarrier_4 idealMvPolynomial, ∃ α, ∃ u ∈ HsInProof, countableAlgebraicNumbers P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hNeInProof J'
      obtain ⟨u, hu, hvImpl⟩ := mvPolynomialNeZero_26 P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, hvImpl⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := hcomapImpl (CardCarrier_4 idealMvPolynomial) (fun J' => AntidiagonalTupleCarrier J'.1 d) (countableAlgebraicNumbers P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη existsCongr hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨hAddIdentity_10 hu, hlowImpl u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact JInvariantUnlikelyIntersections.A.hlInProof (CardCarrier_4 idealMvPolynomial) _ (countableAlgebraicNumbers P d Q) r r η η (W j) (W j ∩ subringMvPolynomial) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (subringMvPolynomial.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory
