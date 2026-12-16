import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.AlgebIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.Z

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

theorem hTHdist : ContainsSpecialLinearCardCondition_8 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli hMem_48 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have hltInProof_2 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have hMatroidIndepIffIdentity : ∀ γ ∈ Γ, ∀ b ∈ L, polynomialInProof_2 Λ u (p1 + γ) b ∈ idealMvPowerSeries_6 (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (polynomialInProof_2 Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have hInjBound : ∀ γ ∈ Γ, ∀ i ∈ J,
      polynomialInProof_2 Λ u (p1 + γ) (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 :=
    fun γ hγ i hi => polynomialEqZero_12 Λ u _ i (zNotMemLattice _ _ (h2 γ hγ i hi))
  have hbase := powMembership_45 Λ hinj J u hu hli Γ p1 hMem_48 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have filterInProof_55 : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      algebIdentity Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have hMvPowerSeriesMembership : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : addSubmonoidInProof), b ∈ L →
          algebIdentity Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * polynomialInProof_2 Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := mulMemSubmodule_7 J _ _ q b hq (bMemSubmodule_3 J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := mulLeAdd_38 (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (hMatroidIndepIffIdentity γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have hIdealMembership_5 : ∀ hValuePos_30 ∈ Γ, ∀ y ∈ Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + hValuePos_30) '' L),
          algebIdentity Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single hValuePos_30 y) := by
        intro hValuePos_30 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, polynomialInProof_2 Λ u (p1 + hValuePos_30) b = ↑(g i) := fun i => (g i).2
        choose bbImpl mvPowerSeries_59 hbbImpl using hg
        have hsplit : Pi.single hValuePos_30 y =
            ∑ i, fun γ => (Pi.single hValuePos_30 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              polynomialInProof_2 Λ u (p1 + γ) (bbImpl i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = hValuePos_30
          · subst hγ
            simp [hbbImpl, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact algebIdentityMembership Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => hMvPowerSeriesMembership _ (bbImpl i) (mvPowerSeries_59 i)
      intro t
      obtain ⟨q0, hq0Impl, hHbase_7⟩ := hbase t
      have hdec : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + γ) '' L) ∧
          z ∈ idealMvPowerSeries_4 m ^ ((s + 1) * T') ∧ t γ - polynomialInProof_2 Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (hHbase_7 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z algebraMapInProof_154 using hdec
      have g1 : algebIdentity Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => polynomialInProof_2 Λ u (p1 + γ) q0) :=
        ⟨q0, monotoneSubmodule_4 J (by omega) hq0Impl, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : algebIdentity Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ hValuePos_30 ∈ Γ, Pi.single hValuePos_30 (Y hValuePos_30)) :=
        algebIdentityMembership Λ u p1 Γ J _ (wt σ T') _ Γ _ fun hValuePos_30 hValueNonneg_24 => hIdealMembership_5 hValuePos_30 hValueNonneg_24 (Y hValuePos_30) (algebraMapInProof_154 hValuePos_30 hValueNonneg_24).1
      have continuousLinearMapInProof : algebIdentity Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact powBoundInProof_926 (wt σ T') hw1 _ (algebraMapInProof_154 γ hγ).2.1⟩
      refine algebIdentity_3 Λ u p1 Γ J _ (wt σ T') _ t _ (algebIdentity_4 Λ u p1 Γ J _ (wt σ T') _ _ _
        (algebIdentity_4 Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) continuousLinearMapInProof) fun γ hγ => ?_
      have hsum : (∑ hValuePos_30 ∈ Γ, Pi.single hValuePos_30 (Y hValuePos_30)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (algebraMapInProof_154 γ hγ).2.2
      linear_combination this
  have hfinalImpl : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have hcountImpl : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (singleZero σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine finsuppLeCard Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => polynomialInProof_2 Λ u (p1 + ↑x))
        ?_ ?_ (finsuppEquivFunOnFinite_14 (singleZero σ T' k)) (injectiveInProof_142 _) (wt σ T') ?_ ?_
      · intro x c q
        exact polynomialIdentity_30 Λ u _ c q
      · intro x i hi
        exact hInjBound x.1 x.2 i hi
      · exact finsuppLtMul σ T' k hltInProof_2 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := filterInProof_55 (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, powIdentity_274 σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at hcountImpl
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := hcountImpl
  exact xLePow_36 _ (144 * D) (K0 + 1) m (by omega) hfinalImpl
