import P.SiegelModularVarieties.ProductLieSubalgebras.ProdEqOne
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem analyticOnNhdInProof_10 {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (mvPolynomialEqLam r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem addIdentity_272 {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : mvPolynomialEqLam r y (u + m) = mvPolynomialEqLam r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem colIdentityIdentity (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) {e : Type} (γ δ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) (hq : q.1 ∈ submoduleInProof_11 g) :
    inrIdentity (γ * δ) q = inrIdentity γ (inrIdentity δ q) := Prod.ext (((j2Impl g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem inrIdentityEqQ (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) {e : Type} (γ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) (hq : q.1 ∈ submoduleInProof_11 g) : inrIdentity γ⁻¹ (inrIdentity γ q) = q := by
  rw [← colIdentityIdentity j2Impl _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((j2Impl g).2.2.1 _ hq) rfl

theorem addMembership_5 (u : ℂ) (hu : u ∈ HsInProof) (m : ℕ) : u + m ∈ HsInProof := by simpa [HsInProof] using hu
theorem iMembership : I ∈ HsInProof := by simp [HsInProof]

theorem analyticOnNhdGt_2 {e : Type} [Fintype e] {β : ℂ → ZModTailDistSigData g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem colIdentity : SubmoduleMvPolynomialCondition_4 := by
  classical
  intro j2Impl hValuationSubringGtPowerSeries analyticOnNhdInProof_3 uniq g d e _ _ h S Γ X r y hS hH hO hNeInProof
  have hact : ∀ β, AnalyticOnNhdSubfieldCondition S r y β → ∀ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y fun u => inrIdentity γ (β u) := fun β hβ γ hγ =>
    ⟨(((hValuationSubringGtPowerSeries g).2.2 γ).1.comp (analyticOnNhdGt_2 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.intermediateFieldAlgebraicNumbers γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AnalyticOnNhdSubfieldCondition S r y β → AnalyticOnNhdSubfieldCondition S r y β' → ∀ u ∈ HsInProof, β u = β' u → Set.EqOn β β' HsInProof :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ HsInProof (mvPolynomialEqLam r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analyticOnNhdInProof_10 r y HsInProof).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I iMembership e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analyticOnNhdInProof_3 g _ e h S Γ hS _ (analyticOnNhdInProof_10 r y HsInProof) hNeInProof u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hallImpl⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, inrIdentity γ (β (I + j)) ∈ T := fun j =>
    hallImpl _ (by rw [← addIdentity_272 r y I j]; exact hβ.2 _ (addMembership_5 _ iMembership j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, inrIdentity (γ j) (β (I + j)) = inrIdentity (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ HsInProof, β (u + m) = inrIdentity ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => addMembership_5 u hu m,
      fun u hu => by rw [← addIdentity_272 r y u m]; exact hβ.2 _ (addMembership_5 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (addMembership_5 _ iMembership j) ?_
    rw [colIdentityIdentity j2Impl _ _ _ (hH _ (hβ.2 _ (addMembership_5 _ iMembership j))), e0, inrIdentityEqQ j2Impl _ _ (hH _ (hβ.2 _ (addMembership_5 _ iMembership _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → inrIdentity (γ j) (β (I + j)) = inrIdentity (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β (u + m) = inrIdentity T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => inrIdentity (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem isOpenMemTarget : PolynomialNatDegreeCondition_6 := by
  intro _ hValuationSubringGtPowerSeries ha2Impl _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, hinImpl⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have hok : AnalyticOnNhdBallMapsToKroneckerData.subalgebraSubring ⟨0, 2, fun t => submoduleInProof_13 γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((hValuationSubringGtPowerSeries g).2.2 γ).1.comp (analyticOnNhdGt_2 hf) fun t ht => hH _ (hinImpl _ (hl t ht)),
      fun t ht => hH _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ (hinImpl _ (hl t ht)))⟩
  have := ha2Impl g _ hok 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨inrIdentity γ (σ b), hS.intermediateFieldAlgebraicNumbers γ hγ _ (hinImpl b (mem_ball_self hr)), ?_⟩
  have e1 : q = inrIdentity γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end SiegelModularVarieties.GaloisOrbitLemmas
