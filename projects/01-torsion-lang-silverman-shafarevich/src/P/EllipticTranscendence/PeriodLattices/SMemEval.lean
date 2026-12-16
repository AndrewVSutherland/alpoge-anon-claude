import Mathlib
import P.EllipticTranscendence.PeriodLattices.SubmoduleMvPolynomial
import P.EllipticTranscendence.PeriodLattices.GermMapCoe
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem algebraMapIdentity_315 (cpowNatInvPow : DiscriminantCondition_2) {w z : ℂ} (hw : w ∈ HsInProof) (hz : z ∈ HsInProof) (h : upperHalfPlaneOfComplex z = upperHalfPlaneOfComplex w) :
    ∃ g : SL(2, ℤ), z = algebraMapInProof_7 g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : discriminantInProof τ = discriminantInProof τ' := by
    rw [← unfoldUpperHalfPlaneEq, ← unfoldUpperHalfPlaneEq]
    exact h.symm
  obtain ⟨g, hg⟩ := cpowNatInvPow τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← algebraMapEqUpperHalfPlane] at h2
  exact h2

theorem sMemEval (cpowNatInvPow : DiscriminantCondition_2) {n : ℕ} (V : MvPolynomialPolynomialConstBallData n) (i : Fin n) (hi : i ∈ V.S) (A B : idealMvPowerSeries)
    (transcendentalZMod : PolynomialEvalCondition A B) :
    ∃ (M : ℕ+) (realInProof_133 : ℝ), 0 ≤ realInProof_133 ∧ ∀ y1Impl : ℝ, realInProof_133 ≤ y1Impl →
      ∀ (condInr : ℕ) (complexInProof_19 : ℂ → ℂ), DifferentiableOn ℂ complexInProof_19 (ball 0 1) →
        (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖complexInProof_19 q‖ ≤ Bd) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (complexInProof_19 q).im) →
      ∃ intermediateFieldPowerSeries : Finset (cardCharZero n),
        (∀ β ∈ intermediateFieldPowerSeries, β.e i = condInr ∧ β.φ i = complexInProof_19 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ HsInProof) → ballInProof z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          instMulIdentityCard B (eeImpl (u + Complex.I * y1Impl) ^ (M : ℕ)) ≠ 0 →
          upperHalfPlaneOfComplex (z i) = instMulIdentityCard A (eeImpl (u + Complex.I * y1Impl) ^ (M : ℕ)) /
            instMulIdentityCard B (eeImpl (u + Complex.I * y1Impl) ^ (M : ℕ)) →
          ∃ β ∈ intermediateFieldPowerSeries, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = algebraMapInProof_7 g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ HsInProof ∧ upperHalfPlaneOfComplex w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.J.symOfApply (V.c k)
    exact ⟨τ, τ.im_pos, by rw [unfoldUpperHalfPlaneEq, hτ]⟩
  choose w hwH hwjImpl using hw
  set F : Fin n → Polynomial idealMvPowerSeries := fun k => isHomogeneousInProof (V.polynomialInProof_32 i k) A B with hArgIdentity
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => isHomogeneousNeZero_2 transcendentalZMod (V.hPolynomialNeZero i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset idealMvPowerSeries), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (aevalIdentity_57 (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = instMulIdentityCard y s / instMulIdentityCard (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := germInProof_8 (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose ePImpl endInProof_4 hP using h2
  set bkImpl : Fin n → idealMvPowerSeries := fun k => hasDerivAtEqEta (ePImpl k) (F k).leadingCoeff with leadingCoeffInProof_5
  have hbkImpl : ∀ k ∈ V.S, bkImpl k ≠ 0 := fun k hk =>
    valueNeZero_234 _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : idealMvPowerSeries), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : idealMvPowerSeries),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ ContainsSpecialLinearPtsCondition : ℝ, ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im →
        instMulIdentityCard y (eeImpl u ^ ((f * m : ℕ+) : ℕ)) / instMulIdentityCard (bkImpl k) (eeImpl u ^ ((f * m : ℕ+) : ℕ)) =
          upperHalfPlaneOfComplex ((e' : ℂ) * u + instMulIdentityCard φ (eeImpl u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := pNat y (bkImpl k) (hbkImpl k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL hFLNePolynomial using h3
  have h4 : ∀ k (y : idealMvPowerSeries) (m : ℕ+), ∃ (e' : ℕ) (φ : idealMvPowerSeries) (ContainsSpecialLinearPtsCondition : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im →
        instMulIdentityCard y (eeImpl u ^ ((fL k y * m : ℕ+) : ℕ)) / instMulIdentityCard (bkImpl k) (eeImpl u ^ ((fL k y * m : ℕ+) : ℕ)) =
          upperHalfPlaneOfComplex ((e' : ℂ) * u + instMulIdentityCard φ (eeImpl u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, ContainsSpecialLinearPtsCondition, h2⟩ := hFLNePolynomial k y hk m
      exact ⟨e', φ, ContainsSpecialLinearPtsCondition, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL mvPolynomialEval_46 pNat_10 hL using h4
  obtain ⟨IntermediateFieldBaseSubmoduleSum, hPNat_4⟩ : ∃ IntermediateFieldBaseSubmoduleSum : ℕ, IntermediateFieldBaseSubmoduleSum = (∏ k ∈ V.S, (ePImpl k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (endInProof_4 k).toFinset, ((ePImpl k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have hMaxEqMaxLe : 0 < IntermediateFieldBaseSubmoduleSum := by
    rw [hPNat_4]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have hNormEqDvdMulOfDvdRight_2 : ∀ k ∈ V.S, (ePImpl k : ℕ) ∣ IntermediateFieldBaseSubmoduleSum := fun k hk => by
    rw [hPNat_4]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (ePImpl k : ℕ)) hk) _
  have hNormEqDvdMulOfDvdRight : ∀ k ∈ V.S, ∀ y ∈ (endInProof_4 k).toFinset, (ePImpl k : ℕ) * (fL k y : ℕ) ∣ IntermediateFieldBaseSubmoduleSum :=
    fun k hk y hy => by
      rw [hPNat_4]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (ePImpl k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (endInProof_4 k).toFinset, (ePImpl k : ℕ) * (fL k y : ℕ)) hk)) _
  set derivationMvPolynomial : Fin n → ℕ := fun k => IntermediateFieldBaseSubmoduleSum / (ePImpl k : ℕ) with pNat_7
  have hdk : ∀ k ∈ V.S, derivationMvPolynomial k * (ePImpl k : ℕ) = IntermediateFieldBaseSubmoduleSum := fun k hk => Nat.div_mul_cancel (hNormEqDvdMulOfDvdRight_2 k hk)
  have hPNat_3 : ∀ k ∈ V.S, derivationMvPolynomial k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → idealMvPowerSeries → ℕ+ := fun k y => Nat.toPNat' (IntermediateFieldBaseSubmoduleSum / ((ePImpl k : ℕ) * (fL k y : ℕ)))
    with pNat_9
  have hmult : ∀ k ∈ V.S, ∀ y ∈ (endInProof_4 k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = derivationMvPolynomial k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := hNormEqDvdMulOfDvdRight k hk y hy
    have he : 0 < (ePImpl k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : IntermediateFieldBaseSubmoduleSum / ((ePImpl k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : derivationMvPolynomial k = (fL k y : ℕ) * c := by
      simp only [pNat_7]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [pNat_9, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have hVolumeBound : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (aevalIdentity_57 (F k) ((q ^ derivationMvPolynomial k) ^ (ePImpl k : ℕ))).IsRoot x →
        ∃ y ∈ endInProof_4 k, x = instMulIdentityCard y (q ^ derivationMvPolynomial k) / instMulIdentityCard (F k).leadingCoeff ((q ^ derivationMvPolynomial k) ^ (ePImpl k : ℕ))) ∧
      (∀ x y : ℂ, instMulIdentityCard B (q ^ IntermediateFieldBaseSubmoduleSum) ≠ 0 → x = instMulIdentityCard A (q ^ IntermediateFieldBaseSubmoduleSum) / instMulIdentityCard B (q ^ IntermediateFieldBaseSubmoduleSum) →
        evalEval x y (V.polynomialInProof_32 i k) = 0 → (aevalIdentity_57 (F k) (q ^ IntermediateFieldBaseSubmoduleSum)).IsRoot y) ∧
      instMulIdentityCard (bkImpl k) (q ^ derivationMvPolynomial k) = instMulIdentityCard (F k).leadingCoeff ((q ^ derivationMvPolynomial k) ^ (ePImpl k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow_3 (derivationMvPolynomial k) (hPNat_3 k hk)).eventually (hP k hk)).and
      (((ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow IntermediateFieldBaseSubmoduleSum hMaxEqMaxLe.ne').eventually (evalEvalEqIsHomogeneous (V.polynomialInProof_32 i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow (derivationMvPolynomial k) (hPNat_3 k hk)).eventually
      (ExistsEventuallyEqPowSmulNonzeroTheory.powIdentity_143 (ePImpl k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hVolumeBound)
  obtain ⟨hNormBound_10, hNormBound_8, hPowEqBy_91⟩ := normBoundInProof_22 hε
  have h5 : ∀ k (y : idealMvPowerSeries), ∃ hDerivationMembership : ℝ, k ∈ V.S → ∀ y1Impl : ℝ, hDerivationMembership ≤ y1Impl →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard (mvPolynomialEval_46 k y (mult k y)) ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)) (ball 0 1) ∧
      (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard (mvPolynomialEval_46 k y (mult k y)) ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)‖ ≤ Bd) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard (mvPolynomialEval_46 k y (mult k y)) ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨hDerivationMembership, hSubgroupZModEqSubmodule⟩ := differentiableOnBound (mvPolynomialEval_46 k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨hDerivationMembership, fun _ => hSubgroupZModEqSubmodule⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose Yc hLocGt using h5
  set univFilter_12 : Finset idealMvPowerSeries := V.S.biUnion (fun k => (endInProof_4 k).toFinset) with univFilterMax
  obtain ⟨Yb, hYbEqLam⟩ := yBound (V.S ×ˢ univFilter_12)
    (fun p => max (Yc p.1 p.2) (pNat_10 p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨IntermediateFieldBaseSubmoduleSum, hMaxEqMaxLe⟩, max (max hNormBound_10 0) Yb, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro y1Impl hy1 condInr complexInProof_19 condInr_2 condInr_4 condInr_3
  have hLeTransIdentity_121 : hNormBound_10 ≤ y1Impl := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have hLeTransIdentity_50 : 0 ≤ y1Impl := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have pairInProof_27 : ∀ k ∈ V.S, ∀ y ∈ (endInProof_4 k).toFinset, Yc k y ≤ y1Impl ∧ pNat_10 k y (mult k y) ≤ y1Impl := by
    intro k hk y hy
    have h := hYbEqLam (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set realInProof_37 : ℝ := Real.exp (-2 * Real.pi * y1Impl) with expInProof_164
  set T : Fin n → Finset idealMvPowerSeries := fun k => if k ∈ V.S ∧ k ≠ i then (endInProof_4 k).toFinset else {0}
    with hTdef
  set hEquiv : (Fin n → idealMvPowerSeries) → Fin n → ℕ := fun σ k =>
    if k = i then condInr else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with condInrMult
  set pNat_5 : (Fin n → idealMvPowerSeries) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then complexInProof_19 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * y1Impl) + instMulIdentityCard (mvPolynomialEval_46 k (σ k) (mult k (σ k))) ((realInProof_37 : ℂ) * q)) else fun _ => w k
    with pNat_8
  have hPiFinsetDifferentiableOn : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (pNat_5 σ k) (ball 0 1) ∧
      (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖pNat_5 σ k q‖ ≤ Bd) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (pNat_5 σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [pNat_8, if_pos hki]
      exact ⟨condInr_2, condInr_4, condInr_3⟩
    · by_cases hk : k ∈ V.S
      · have hPowEqPowSucc : σ k ∈ (endInProof_4 k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [hTdef, if_pos (And.intro hk hki)] using this
        simp only [pNat_8, if_neg hki, if_pos hk]
        exact hLocGt k (σ k) hk y1Impl (pairInProof_27 k hk (σ k) hPowEqPowSucc).1
      · simp only [pNat_8, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → idealMvPowerSeries) → σ ∈ Fintype.piFinset T → cardCharZero n := fun σ hσ =>
    submoduleMvPolynomial_11 (hEquiv σ) (pNat_5 σ) (fun k => (hPiFinsetDifferentiableOn σ hσ k).1)
      (existsAevalAevalRoots _ (fun k => (hPiFinsetDifferentiableOn σ hσ k).2.1) (fun k => (hPiFinsetDifferentiableOn σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, submoduleMvPolynomial_11, condInrMult], by simp [mk, submoduleMvPolynomial_11, pNat_8], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, submoduleMvPolynomial_11, condInrMult, hki, hk], w k, fun q => by
      simp [mk, submoduleMvPolynomial_11, pNat_8, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := eeImpl (u + Complex.I * y1Impl) with pNat_4
    have hq0Impl : q0 ≠ 0 := valueNeZero_199 _
    have hDistEqBy_47 : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact hPowEqBy_91 _ (by simp; linarith)
    have hE := hball hDistEqBy_47 (Set.mem_compl_singleton_iff.mpr hq0Impl)
    change instMulIdentityCard B (q0 ^ IntermediateFieldBaseSubmoduleSum) ≠ 0 at hB
    change upperHalfPlaneOfComplex (z i) = instMulIdentityCard A (q0 ^ IntermediateFieldBaseSubmoduleSum) / instMulIdentityCard B (q0 ^ IntermediateFieldBaseSubmoduleSum) at hA
    have hex : ∀ k, ∃ y : idealMvPowerSeries, k ∈ V.S → k ≠ i → y ∈ endInProof_4 k ∧
        upperHalfPlaneOfComplex (z k) = instMulIdentityCard y (q0 ^ derivationMvPolynomial k) / instMulIdentityCard (F k).leadingCoeff ((q0 ^ derivationMvPolynomial k) ^ (ePImpl k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have oneLeExpExp := (hE k hk).2.1 (upperHalfPlaneOfComplex (z i)) (upperHalfPlaneOfComplex (z k)) hB hA (V.hPolynomialEqZero i hi k hk (ballInProof z) hV)
        rw [← hdk k hk, pow_mul] at oneLeExpExp
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (upperHalfPlaneOfComplex (z k)) oneLeExpExp
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose hValueNonneg_29 algebraMapInProof_146 using hex
    set σ : Fin n → idealMvPowerSeries := fun k => if k ∈ V.S ∧ k ≠ i then hValueNonneg_29 k else 0 with hRoots_5
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [hRoots_5, hTdef, if_pos h]
        exact Multiset.mem_toFinset.mpr (algebraMapInProof_146 k h.1 h.2).1
      · simp [hRoots_5, hTdef, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have hHBound_2 : (mk σ hσ).β u k ∈ HsInProof := ltOfLtOfLeMem _ hu k
    apply algebraMapIdentity_315 cpowNatInvPow hHBound_2 (hz k)
    by_cases hk : k ∈ V.S
    · have hPowEqPowSucc : σ k = hValueNonneg_29 k := by simp [hRoots_5, hk, hki]
      obtain ⟨hy, hx⟩ := algebraMapInProof_146 k hk hki
      have nonnegativeGt : hValueNonneg_29 k ∈ (endInProof_4 k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (hValueNonneg_29 k) (mult k (hValueNonneg_29 k)) hk).2 (u + Complex.I * y1Impl) (by
        have := (pairInProof_27 k hk (hValueNonneg_29 k)   nonnegativeGt).2
        simp
        linarith)
      rw [hmult k hk (hValueNonneg_29 k) nonnegativeGt, ← pNat_4, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, submoduleMvPolynomial_11, cardCharZero.β,    condInrMult, pNat_8, if_neg hki, if_pos hk, hPowEqPowSucc]
      rw [← addEqExp_10, ← pNat_4]
      ring
    · rw [show upperHalfPlaneOfComplex (z k) = V.c k from V.const k hk (ballInProof z) hV, ← hwjImpl k]
      congr 1
      simp [mk, submoduleMvPolynomial_11, cardCharZero.β, condInrMult, pNat_8, hki, hk]

end

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
