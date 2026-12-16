import P.SiegelModularVarieties.ProductLieSubalgebras.PowBound
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial2
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial
import P.SiegelModularVarieties.AnalyticDiscs.ArsinhInfDist
import P.SiegelModularVarieties.AnalyticDiscs.MulActionUniv
import P.SiegelModularVarieties.ProductLieSubalgebras.ValuationEqOne
import P.SiegelModularVarieties.AnalyticDiscs.EquivPerm
import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition2
set_option autoImplicit false
noncomputable section
section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
theorem leRflLeDivIffMap : StarRingEndNcardCondition → ContainsSpecialLinearNcardCondition_2 := by
  intro intermediateFieldIdentity R₀ hR
  refine ⟨80804, SiegelOptimalBounds.integralBoundEqMin hR (SiegelOptimalBounds.Le.lamInProof_2 (by norm_num) (SiegelOptimalBounds.Le.add (SiegelOptimalBounds.Le.mvPolynomialOfNat le_rfl) (SiegelOptimalBounds.Le.mvPolynomialOfNat le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY logInProof_151 hρ ht hk => ?_⟩
  have algebraMapInProof_148 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have e4 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have hValuePos_3 : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have a4Impl : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) algebraMapInProof_148) algebraMapInProof_148
      have ackBound_2 : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have hNormLeMul_3 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → BoundCondition (MinInfDistCondition P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact intermediateFieldIdentity P a u η _ x k₁ hP hn hu hValuePos_3 (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := intermediateFieldIdentity P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) hValuePos_3
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have hopImpl : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → MinInfDistCondition P s s' := fun s s' hs hd => by
    refine infDistLeInfDistAddDistDistEqNorm hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have finCasesExacts : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, hValuationEqBy_3⟩ := equivLeCard hP (fun p => p.im - t.im) η hValuePos_3
  obtain ⟨i, hi, hHomogeneousIdentity⟩ := equivLeCard hP (fun p => p.re) η hValuePos_3
  have hy := small j hj
  have hx := small i hi
  have y0Impl : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy y0Impl hValuationEqBy_3
  generalize 2 * i * η = x at hx x0 hHomogeneousIdentity
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg y0Impl]
  have casesZero : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have tiImpl := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : MinInfDistCondition P t (t + y * I) := hopImpl _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := hNormLeMul_3 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using hValuationEqBy_3 p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have s3Impl := hNormLeMul_3 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using hHomogeneousIdentity p hp)
    (by linarith) (abs_le.2 ⟨by linarith [tiImpl.1], by linarith [tiImpl.2]⟩)
  have s4Impl : MinInfDistCondition P 0 x := hopImpl _ _ finCasesExacts (by rw [zero_sub, norm_neg, casesZero]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at s3Impl
  exact ((((boundConditionIff_3.2 s1).trans s2).trans (s3Impl.symm MinInfDistCondition.symm)).trans (boundConditionIff_3.2 (s4Impl.symm _ _))).mvPolynomialIdentity_6 hk₂
    (hopImpl _ _ finCasesExacts (by rw [sub_self, norm_zero]; positivity))
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
theorem moveTwoMap : SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5 → IsAlgClosedCharZeroCondition_3 → ContainsSpecialLinearNcardCondition_2 → MatrixCondition_3 → MvPolynomialSubgroupCondition_42 → ContainsSpecialLinearMvPolynomial_5 := by
  classical
  intro j2Impl analyticOnNhdInProof_2 move two smImpl univEvalGt R₀ hR
  obtain ⟨C, boundedDegreeMvPolynomial_6, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) boundedDegreeMvPolynomial_6)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY logInProof_151 hρ hColMembership ⟨q₀, hq₀⟩ hj => ?_⟩
  have comapIffValuation : submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := univEvalGt g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ pMemIdeal S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [pMemIdeal]
  let act := mulActionUniv j2Impl hc hH b o
  let el : pMemIdeal S b o Set.univ → AnalyticOnNhdBallMapsToKroneckerData g := fun p => ⟨p.1.1, infDist p.1.1 (evalGt h b o), fun t => (σ p.1 t).1⟩
  let r : pMemIdeal S b o Set.univ → pMemIdeal S b o Set.univ → Prop := fun p q =>
    MinInfDistCondition (evalGt h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : pMemIdeal S b o Set.univ) s, BoundCondition (MinInfDistCondition (evalGt h b o)) k x.1.1 s →
      ∃ y : pMemIdeal S b o Set.univ, y.1.1 = s ∧ BoundCondition r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, boundConditionIff.1 hs, boundConditionIff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := boundConditionIff_2.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.tailGtIffFrame hP hn)⟩, rfl, boundConditionIff_2.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, coefficientNormInProof, -, coefficientNormMvPolynomial⟩ := hColMembership b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (pMemIdeal S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : pMemIdeal S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) coefficientNormInProof, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : pMemIdeal S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := smImpl Γ (pMemIdeal S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ maximalIdealIdentity (evalGt h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY logInProof_151 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' comapIffValuation hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := coefficientNormMvPolynomial q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨submonoidInProof, G2⟩ := key
  have adj : ∀ x y, r x y → InrInlCondition_2 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, BoundCondition r k f₀ (γ • x) → BoundCondition InrInlCondition_2 (k + 1) (el f₀) ((el x).map (submoduleInProof_13 γ.1)) :=
    fun k γ x a => boundConditionIff_2.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (submonoidInProof.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : ZModTailDistSigData g e => submoduleInProof_13 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}
theorem coefficientNormInProof_15 : coefficientNormImpl → TendstoFilterCondition → ContainsSpecialLinearAevalIdentity := by
  intro l1 l2Impl g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ pNeEval g, ∀ x, 0 ≤ aevalIdentity_28 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : submoduleAddSubmonoid g) (x : idealMvPowerSeries_2 g → ℝ), castMatrix ℝ γ *ᵥ (castMatrix ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec]
  have hZImpl : ∀ (γ : submoduleAddSubmonoid g) (B : ℝ), Bd B (castMatrix ℝ γ) → Bd B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    refine SiegelOptimalBounds.castLeRBound (SiegelOptimalBounds.xLeAdd (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => aevalIdentityIdentity_37 l2Impl γ τ hτ x, leTransInr τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => singleMulLeMulOfNonnegLeft l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hEImpl x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hZImpl _ _ ?_, hZImpl _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hEImpl x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hEImpl x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change aevalIdentity_28 _ _ ≤ κ * aevalIdentity_28 _ _ ∧ aevalIdentity_28 _ _ ≤ κ * aevalIdentity_28 _ _
    rw [← hx γ x, aevalIdentityIdentity_37 l2Impl γ τ hτ, aevalIdentityIdentity_37 l2Impl γ τ' hτ']
    exact hE _
  · have e : ofRealIdentity τ' = J (Fin g) ℝ * matrixInProof_17 τ' := by
      unfold matrixInProof_17
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine matrixMulApply_5 _ _ (isHermitianPosSemidef _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← aevalIdentityEqMatrix_2]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (aevalIdentityLeB τ B h i) (by linarith))
  · refine singleMulLeMulOfNonnegLeft l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : aevalIdentity_28 τ _ ≤ κ * aevalIdentity_28 τ' _ := (hE (castMatrix ℝ γ *ᵥ x)).2
    rw [e, aevalIdentityIdentity_37 l2Impl γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine singleMulLeMulOfNonnegLeft l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← aevalIdentityIdentity_37 l2Impl γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
theorem sepResMap : SubsemiringDepCondition → PolynomialNatDegreeCondition → MvPolynomialExpCondition → MvPolynomialBallCondition_2 → ContainsSpecialLinearMvPolynomial := by
  classical
  intro metricStrictBound sep res mvPolynomialNeZero_14 R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, hNeInProof⟩ := mvPolynomialNeZero_14 d h X hX hS h0
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := addLePow_101 X Z hX hZImpl
  obtain ⟨q, hq1Impl, hq2Impl⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have hq0Impl : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq1Impl
  have hqnImpl : 0 < q := by exact_mod_cast hq0Impl
  have hqCImpl : (q : ℂ) ≠ 0 := by exact_mod_cast hqnImpl.ne'
  have hAlgebraMapIdentity_19 : (q : ℝ) ≤ Real.exp Z := hq2Impl.trans (Real.exp_le_exp.2 (by linarith))
  have hZ1 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have logInProof_154 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ HsInProof,
      eval (mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) y u) (mvPolynomialInProof_16 h) ≠ 0 := by
    intro y hy u hu
    refine hNeInProof y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ hq0Impl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq1Impl (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ hqCImpl]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using hZ1
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos hq0Impl, hZImpl, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) hq2Impl hq0Impl.le (Real.exp_pos _).le
  have hb0Impl := logInProof_154 _ (mem_ball_self hε) I (by simp [HsInProof])
  obtain ⟨hfin, D, hD0, hDd, hD⟩ := metricStrictBound _ _ _ hb0Impl
  have hdegImpl : ((mvPolynomialInProof_16 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, hLeTransIdentity_86⟩ := totalDegreeNeZero_3 D hD0
  have hWithZeroIdentity_4 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((mvPolynomialInProof_16 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans hDd
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, logInProof_154, hD, hLeTransIdentity_86, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) hdegImpl, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ hLeTransIdentity_86 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [evalGt, mvPolynomialInProof_16]
  · obtain ⟨f, hf1, hf2, hf3Impl⟩ := res _ h X Z q A (fun i => o i) hS hqnImpl hAlgebraMapIdentity_19 fun i => ⟨hA i, by simpa using hWithZeroIdentity_4 i⟩
    simp only [Int.cast_natCast, ← hb] at hf3Impl
    have rEqZero : f ≠ 0 := by
      rintro rfl
      have := hf3Impl 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ hqCImpl) hb0Impl this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero rEqZero)
      (Polynomial.natDegree_X_mul rEqZero).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 toNNRealSubmodule)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ powBoundInProof_3) (by positivity))
      push_cast
      gcongr
    have h6Impl : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ evalGt (mvPolynomialInProof_16 h) (mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, hf3Impl, show eval _ (mvPolynomialInProof_16 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => h6Impl p p' (h7 p hp) (h7 p' hp')⟩
    · have := h6Impl p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact hb0Impl (by simpa [evalGt] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 addLePow)))
  · have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hqcImpl : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hMLeIntermediateField : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 n2Impl)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) hZ1
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  hAevalGtElim]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hAevalGtElim.le
    · rw [Real.exp_add, Real.exp_log  hAevalGtElim]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos hAevalGtElim, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) hAevalGtElim.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul hAlgebraMapIdentity_19 (hWithZeroIdentity_4 i) (by positivity) (by positivity)) hMLeIntermediateField (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 hAevalGtElim.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}
theorem cEqPow_2 (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem submoduleInProof_182 : SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 → ComputableTrdegCondition → MvPolynomialSubgroupCondition_17 → ContainsSpecialLinearMvPolynomial_5 → AevalIdentityArithmeticAction → EqvSymCondition → AnalyticOnNhdMapsToCondition_3 → submoduleInProof_70 → MvPolynomialSubgroupCondition_10 → BallAlgebraicIndependentCondition → ContainsSpecialLinearMvPolynomial → MapsToCondition → MvPolynomialSubgroupCondition_3 → ContainsSpecialLinearMvPolynomial_3 := by
  classical
  intro j2Impl _ powBoundLeTrans specialisesElim isHomogeneousDvdCastRingHom short valuationEqOne_5 ch prodEqOne colIdentity isOpenMemTarget ind bp uniqInProof_5 evalEqZero_3 g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := cEqPow_2 c₁ C c₀
  obtain ⟨_, -, E1Impl⟩ := valuationEqOne_5 g
  obtain ⟨_, -, E2⟩ := valuationEqOne_5 (g + g)
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 2 hLe_138)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun d e _ _ X h S Γ ρ hX heightLeFinrank hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, n2Impl⟩ := hc X hX
  have hF := evalEqZero_3 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hNeInProof, hD, ho, hfin, hnon, hcard, hsep, logHeightLeNum⟩ :=
    bp d h X hX heightLeFinrank (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNeInProof a (mem_ball_self hε) I iMembership
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hHahnSeriesIdentity : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hok, hc0, hR, hk, hLogBound_36, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hHahnSeriesIdentity))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (powBoundLeTrans _ _ e _ S Γ hS hcon.nonempty _ hb)
    (isHomogeneousDvdCastRingHom _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hLamIdentity_3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hVLeK : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hEqInProof_39 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hIndepEqMono : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hVLeK hEqInProof_39 hIndepEqMono n1
  generalize X ^ c = W at n1 n2Impl ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpEqBy_25 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hAddLePmin : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (powLeExp_11 k 0 V hVLeK (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hvImpl⟩ := uniqInProof_5 g
  have han : ∀ j (D : Set (submoduleInProof_9 (g + g))), AnalyticOnNhd ℂ (symSubmatrix j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = fromBlocksSym fun j => symSubmatrix j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hvImpl v).1]
  have hm : ∀ p ∈ S, ∀ j, symSubmatrix j p.2.1 ∈ submoduleInProof_11 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, symSubmatrix j (submoduleInProof_13 γ.1 p.2.1) = submoduleInProof_13 (ρ j γ) (symSubmatrix j p.2.1) := fun p hp γ j => by
    have := ((hvImpl _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hvImpl _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (symSubmatrix j p.2.1)) (sym (symSubmatrix j q.2.1)) := fun p hp q hq κ hκ =>
    ((hvImpl _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨mvPolynomialInProof_1018, h₀⟩ := hLogBound_36 0 (mem_ball_self hok.1)
  obtain ⟨ε', hε', valuationAlgebraMap_5⟩ := isOpenMemTarget _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hBallSubsetBallIdentity := hNeInProof y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : mvPolynomialEqLam r y I ∈ ball (mvPolynomialEqLam r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hFieldTermLeMul, hbrImpl⟩ := colIdentity _ d e _ S Γ X r y hS hH hO hBallSubsetBallIdentity
  obtain ⟨T₀, hT₀, hTS, hAInProof_3⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y β ∧ β I = inrIdentity γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3Impl⟩ := valuationAlgebraMap_5 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hFieldTermLeMul I iMembership _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hok).1 a' hst).2.1
    rw [hc0, e0] at e2
    have e4 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3Impl).2.2.2.1 γ
    rw [← symEqArithmeticAction j2Impl γ _ (hH _ hq'), ← symEqArithmeticAction j2Impl γ _ (hH _ hq)] at e4
    have e5 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq'))).2 _ hAddLePmin e2).2.2.1 3 _ zero_le_three e4
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq))).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hWeightNotMem hNotMemEraseIdentity using h1
  have h2 := fun i => (hbrImpl _ (hβ i)).2
  choose mapsToIdentity T hT hp0 hpX hper using h2
  have hM := fun i j => prodEqOne g (mapsToIdentity i) (fun u => symSubmatrix j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhdGt_2 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (symSubmatrix j (a₀.β 0)) ∈ pNeEval g := hm _ h₀
  have hsa : ∀ v ∈ submoduleInProof_11 g, ∀ δ : submoduleAddSubmonoid g, arithmeticActionImpl δ.1 (sym v) ∈ pNeEval g := fun v hvImpl δ => by
    rw [← symEqArithmeticAction j2Impl δ v hvImpl]
    exact ((j2Impl g).2.2.2 δ v hvImpl).2.1
  have hok' : (a₀.map (symSubmatrix false)).subalgebraSubring :=
    (((ch _ 0 a₀ hok).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, mapsToIdentity, fun i => ⟨T i, hT i⟩, _, a₀.map (symSubmatrix false), fun j => sym (symSubmatrix j (a₀.β 0)),
    ⟨hind, hr, hBallSubsetBallIdentity, hT₀, hβ, fun β' hβ' => ?_, hFieldTermLeMul, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hok', hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hMLeIntermediateField hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I iMembership
    obtain ⟨δ, hδ, hmem⟩ := hAInProof_3 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hbrImpl _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hWeightNotMem, Equiv.symm_apply_apply, ← colIdentityIdentity j2Impl _ _ _ (hH _ hq), inrIdentityEqQ j2Impl _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hok).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hok').1 _ s1).1).2.1 ((a₀.map (symSubmatrix false)).map (submoduleInProof_13 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hLogBound_36 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (specialisesElim _ Unit InrInlCondition_2 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((specialisesElim _ Unit InrInlCondition_2 (fun _ _ => True) k 1 _ _ (a₀.map (symSubmatrix false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (submoduleInProof_13 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hok).1 _ hδ).2.1
    rw [hc0] at e2
    have e3Impl : Eqv (2 ^ k) (sym (symSubmatrix j (a₀.β 0))) (sym (symSubmatrix j (submoduleInProof_13 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.intermediateFieldAlgebraicNumbers δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, symEqArithmeticAction j2Impl _ _ (hm _ h₀ j)] at e3Impl
    exact (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ hAddLePmin e3Impl).2.1 _
      (le_trans (by linarith) (hk3.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hLogBound_36 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (logHeightLeNum m Q hQ hMLeIntermediateField)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := logHeightLeNum 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← symEqArithmeticAction j2Impl α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 n2Impl)
  · have hI := (hβ i).2 I iMembership
    have e1 : Eqv (Real.exp V) (sym (symSubmatrix j (a₀.β 0))) (sym (symSubmatrix j (β i I).1)) := hE _ h₀ _ hI _ (hNotMemEraseIdentity i) j
    have hsIImpl : sym (symSubmatrix j (β i I).1) ∈ pNeEval g := hm _ hI j
    have hp := (powLeExp_11 k (mapsToIdentity i) V hVLeK (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ mapsToIdentity i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((E1Impl _ (hs₀ j)).2.2.2 _ hsIImpl).2 _ hV1 e1
    have hVV : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((E1Impl _ hsIImpl).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3Impl := (((E1Impl _ hsIImpl).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have e4 := (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3Impl
      exact (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hVV hV1) e4).2.1 _ hVW
    · have e2 := (((E1Impl _ hsIImpl).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((mapsToIdentity i : ℝ) - 2)]) hp)
      exact (((E1Impl _ (hs₀ j)).2.2.2 _ hb.1).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hExpEqBy_25
end SiegelModularVarieties.GaloisOrbitLemmas
end
