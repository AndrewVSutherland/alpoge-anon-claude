import Mathlib
import P.EllipticTranscendence.ModularGroupAction.NormAddLeNormIntCast
import P.EllipticTranscendence.ModularGroupAction.DifferentiableOnBallCondition
import P.EllipticTranscendence.ModularGroupAction.IffHu
import P.EllipticTranscendence.ModularGroupAction.LamHgoodPolynomial
import P.EllipticTranscendence.ModularGroupAction.MaxSynthPendingDepth
import P.EllipticTranscendence.ModularGroupAction.PushFinCases
import P.EllipticTranscendence.ModularGroupAction.IdealCondition
import P.EllipticTranscendence.PeriodLattices.IdealCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem differentiableInProof_19 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => matrixPowerSeries θ (z i) (z k)) := by
  simp only [matrixPowerSeries, overInProof_10, singleInProof_8, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem polynomialGt_5 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => polynomialInProof_2 θ (z i) (z k)) (univInProof_16 n) := by
  have hD : DifferentiableOn ℂ modularFormDiscriminant_6 HsInProof := JInvariantUnlikelyIntersections.J.mulIdentityOfReal.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => modularFormDiscriminant_6 (z i)) (univInProof_16 n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => modularFormDiscriminant_6 (z k)) (univInProof_16 n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((differentiableInProof_19 θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem specIdentity_53 {n : ℕ} (X : IndepCondition n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r))
    (hθ : ∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : cardCharZero n) (γ γ' : Fin n → SL(2, ℤ)) (hg : ValuationCondition X.α0 (arithmeticActionInProof_3 γ P))
    (hg' : ValuationCondition X.α0 (arithmeticActionInProof_3 γ' P)) {u : ℂ} (hu : u ∈ HsInProof) :
    specInProof θ i k (arithmeticActionInProof_3 γ' P) u = specInProof θ i k (arithmeticActionInProof_3 γ P) u := by
  have hcomp : ∀ v ∈ HsInProof, arithmeticActionImpl (γ' * γ⁻¹) (arithmeticActionInProof_3 γ P v) = arithmeticActionInProof_3 γ' P v := by
    intro v hvImpl
    rw [MatrixGroupsMaxSynthPendingDepthTheory.arithmeticActionEqMul (γ' * γ⁻¹) γ P hvImpl, inv_mul_cancel_right]
  have hgood : ValuationCondition X.α0 (fun v => arithmeticActionImpl (γ' * γ⁻¹) (arithmeticActionInProof_3 γ P v)) :=
    MatrixGroupsMaxSynthPendingDepthTheory.algebIdentity_3 X.α0 hg' (fun v hvImpl => (hcomp v hvImpl).symm)
  have hΓ : ValuationConditionArithmeticAction_3 X.α0 (γ' * γ⁻¹) := hFDifferentiableOn n X.α0 (γ' * γ⁻¹) (arithmeticActionInProof_3 γ P) hg hgood
  have lamInProof_92 := pushInProof_10 maxSynthPendingDepthInProof_9 n X i hi k hk hik θ hbrImpl hθ (γ' * γ⁻¹) hΓ
  have lamInProof_111 := unfoldPolynomial_2 θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => lamInProof_92 p)
  have hz := JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.ballInProof_3 γ P hu
  show polynomialInProof_2 θ (arithmeticActionInProof_3 γ' P u i) (arithmeticActionInProof_3 γ' P u k) = polynomialInProof_2 θ (arithmeticActionInProof_3 γ P u i) (arithmeticActionInProof_3 γ P u k)
  rw [← hcomp u hu]
  exact lamInProof_111 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem specIdentity_52 {n : ℕ} (X : IndepCondition n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r))
    (hθ : ∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : cardCharZero n) (γ : Fin n → SL(2, ℤ)) (hg : ValuationCondition X.α0 (arithmeticActionInProof_3 γ P)) {u : ℂ} (hu : u ∈ HsInProof) :
    specInProof θ i k (arithmeticActionInProof_3 γ P) (u + 1) = specInProof θ i k (arithmeticActionInProof_3 γ P) u := by
  have hg1 := iffHu n X.α0 γ P hg
  rw [← specIdentity_53 X hi hk hik θ hbrImpl hθ P γ _ hg hg1 hu]
  simp only [specInProof, JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.arithmeticActionIdentity_109]

def notInPrime {n : ℕ} (α0 : cardCharZero n) (𝓑 : Set (cardCharZero n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ HsInProof ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ValuationCondition α0 (arithmeticActionInProof_3 γ' β) ∧
    ∃ u' ∈ R, α u = arithmeticActionInProof_3 γ' β u'}

theorem countableIdentity_7 (c : ℂ) : {w | w ∈ HsInProof ∧ upperHalfPlaneOfComplex w = c}.Countable := by
  by_cases h : {w | w ∈ HsInProof ∧ upperHalfPlaneOfComplex w = c}.Nonempty
  · obtain ⟨finsuppStrictBound, hw0, hj0⟩ := h
    have := JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory.countableInProof_17
    refine (Set.countable_range fun g : SL(2, ℤ) => algebraMapInProof_7 g finsuppStrictBound).mono ?_
    rintro w ⟨hw, hj⟩
    have hjj : discriminantInProof (⟨finsuppStrictBound, hw0⟩ : UpperHalfPlane) = discriminantInProof ⟨w, hw⟩ := by
      rw [← unfoldUpperHalfPlaneEq, ← unfoldUpperHalfPlaneEq]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 _ _ hjj
    refine ⟨g, ?_⟩
    show algebraMapInProof_7 g ((⟨finsuppStrictBound, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem idealBound_2 {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (𝓑 : Set (cardCharZero n)) (valueEqZero_27 : Set (Fin n → ℂ))
    (hcov : C.V ⊆ valueEqZero_27 ∪ ⋃ β ∈ 𝓑, ballInProof '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ HsInProof) (hW : arithmeticActionInProof_3 γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ HsInProof) ∧ ballInProof z ∈ valueEqZero_27}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, arithmeticActionInProof_3 γ P u = arithmeticActionInProof_3 γ' β u' := by
  have hz : ∀ j, arithmeticActionInProof_3 γ P u j ∈ HsInProof := Set.mem_univ_pi.1 (JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.ballInProof_3 γ P hu)
  have hV : ballInProof (arithmeticActionInProof_3 γ P u) ∈ C.V := by
    have e : ballInProof (arithmeticActionInProof_3 γ P u) = ballInProof (P.β u) :=
      JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.arithmeticActionIdentity_47 JInvariantUnlikelyIntersections.J.mulIdentityOfReal γ (fun j => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : ballInProof (arithmeticActionInProof_3 γ P u) ∉ valueEqZero_27 := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', hMemUnivPi_3, rfl⟩, hx⟩ := h
    have hcoord : ∀ j, ∃ g : SL(2, ℤ), arithmeticActionInProof_3 γ P u j = algebraMapInProof_7 g (β.β u' j) := by
      intro j
      have hb := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β (rInclusion hMemUnivPi_3) j
      have hjj : discriminantInProof (⟨β.β u' j, hb⟩ : UpperHalfPlane) = discriminantInProof ⟨arithmeticActionInProof_3 γ P u j, hz j⟩ := by
        rw [← unfoldUpperHalfPlaneEq, ← unfoldUpperHalfPlaneEq]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 _ _ hjj
      refine ⟨g, ?_⟩
      show arithmeticActionInProof_3 γ P u j = algebraMapInProof_7 g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, ← hg]
    choose γ' hγ' using hcoord
    exact ⟨β, hβ, γ', u', hMemUnivPi_3, funext hγ'⟩

theorem algebraMapEqPull {n : ℕ} (X : IndepCondition n) (𝓑 : Set (cardCharZero n)) (memUnivPi : 𝓑.Finite)
    (hov : ∀ β ∈ 𝓑, Over β X.C) (valueEqZero_27 : Set (Fin n → ℂ)) (hV0 : valueEqZero_27.Finite)
    (hcov : X.C.V ⊆ valueEqZero_27 ∪ ⋃ β ∈ 𝓑, ballInProof '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n)
    (hP : Over P X.C) (hg : ValuationCondition X.α0 (arithmeticActionInProof_3 γ P)) : (notInPrime X.α0 𝓑 (arithmeticActionInProof_3 γ P)).Countable := by
  classical
  have := JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory.countableInProof_17
  have : Countable 𝓑 := memUnivPi.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ HsInProof) ∧ ballInProof z ∈ valueEqZero_27} with hWdef
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => countableIdentity_7 (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨ballInProof z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (arithmeticActionInProof_3 γ P) (fun p => arithmeticActionInProof_3 p.1 p.2.1)
  have hA : ∀ m, PowerSeriesCoeffCondition X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, hov _ p.2.2, rfl⟩
  let matrixInProof_7 : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    arithmeticActionInProof_3 γ P u = arithmeticActionInProof_3 p.1 p.2.1 v
  have hEx : ∀ u ∈ HsInProof, arithmeticActionInProof_3 γ P u ∉ W → matrixInProof_7 u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', hMemUnivPi_3, he⟩ := idealBound_2 X.C 𝓑 valueEqZero_27 hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', hMemUnivPi_3, he⟩
  let pick : ℂ → ι := fun u => if h : matrixInProof_7 u then some (Classical.choose h) else none
  have hMatrix_16 : ∀ u, (h : matrixInProof_7 u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have hMonomialIdentity : ∀ u ∈ HsInProof, arithmeticActionInProof_3 γ P u ∉ W → ∃ v ∈ HsInProof, A (pick u) v = arithmeticActionInProof_3 γ P u := by
    intro u hu hW'
    have h := hEx u hu hW'
    obtain ⟨v, aevalPderiv_4, hvImpl⟩ := Classical.choose_spec h
    refine ⟨v, rInclusion aevalPderiv_4, ?_⟩
    rw [hMatrix_16 u h]
    exact hvImpl.symm
  have hS : X.C.S.Nonempty := X.overInProof_16.mono X.hS0Inclusion
  have hc := valuationConditionCountable n X.C X.α0 (arithmeticActionInProof_3 γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W HsInProof pick hW
    subset_rfl hMonomialIdentity
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', hgood⟩ := hcon
  have h := hEx u hu hW'
  obtain ⟨v, aevalPderiv_4, hvImpl⟩ := Classical.choose_spec h
  rw [hMatrix_16 u h] at hgood
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, hgood,
    v, aevalPderiv_4, hvImpl⟩


theorem monoValuationCondition (hC : DifferentiableOnBallCondition_9) : JInvariantUnlikelyIntersections.I.IndepConditionColIdentityCondition := by
  intro n X i hi k hk hik θ hbrImpl hθ
  classical
  have hS : X.C.S.Nonempty := X.overInProof_16.mono X.hS0Inclusion
  obtain ⟨𝓑, hIdealCondition, hov, valueEqZero_27, hV0, hcov⟩ := JInvariantUnlikelyIntersections.P.idealCondition_5 n X.C hS
  set G : Set (cardCharZero n) := {β | β ∈ 𝓑 ∧ ∃ γ, ValuationCondition X.α0 (arithmeticActionInProof_3 γ β)} with hGdef
  have hGf : G.Finite := hIdealCondition.subset fun β h => h.1
  let hZeroGe_2 : cardCharZero n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, ValuationCondition X.α0 (arithmeticActionInProof_3 γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, ValuationCondition X.α0 (arithmeticActionInProof_3 (hZeroGe_2 β) β) := by
    intro β hβ
    simp only [hZeroGe_2, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have hgex : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ HsInProof, g (eeImpl u) = specInProof θ i k (arithmeticActionInProof_3 (hZeroGe_2 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := specBound_2 θ i k (hZeroGe_2 β) β
    exact hC _ K (JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.differentiableOnGt_2 ⟨_, β, hov β hβ.1, rfl⟩ (polynomialGt_5 θ i k))
      (fun u hu => specIdentity_52 X hi hk hik θ hbrImpl hθ β (hZeroGe_2 β) (hγs β hβ) hu) hK
  choose! g hgd hgeImpl using hgex
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq hIsMaximalIdentity using hmax
  have hHc : ¬ HsInProof.Countable :=
    JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory.notCountable JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory.isOpenInProof_4 ⟨Complex.I, by simp [HsInProof]⟩
  have hValuationConditionIdentity : ValuationCondition X.α0 (arithmeticActionInProof_3 1 X.α0) := by rw [arithmeticActionIdentity_99]; exact valuationCondition_14 X.α0
  have hDetIdentityDistinct : G.Nonempty := by
    have hc := algebraMapEqPull X 𝓑 hIdealCondition hov valueEqZero_27 hV0 hcov 1 X.α0 X.hoverImpl hValuationConditionIdentity
    have hns : ¬ HsInProof ⊆ notInPrime X.α0 𝓑 (arithmeticActionInProof_3 1 X.α0) := fun h => hHc (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, hubImpl⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ValuationCondition X.α0 (arithmeticActionInProof_3 γ' β) ∧
        ∃ u' ∈ R, arithmeticActionInProof_3 1 X.α0 u = arithmeticActionInProof_3 γ' β u' := by
      by_contra hcon
      exact hubImpl ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨hAevalEqDFunLike, hAddBound_15, hExistsMaxImage_7⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf hDetIdentityDistinct
  set M : ℝ := ‖g hAevalEqDFunLike (q hAevalEqDFunLike)‖ with hM
  have hPowEqHbound : ∀ β ∈ G, ∀ u' ∈ R, ‖specInProof θ i k (arithmeticActionInProof_3 (hZeroGe_2 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← hgeImpl β hβ u' (rInclusion hu')]
    have hq' : eeImpl u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, normEqExp, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (hIsMaximalIdentity β hβ hq').trans (hExistsMaxImage_7 β hβ)
  have hMemUnivPi : ∀ (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n), ∀ u ∈ HsInProof,
      u ∉ notInPrime X.α0 𝓑 (arithmeticActionInProof_3 γ P) → ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤ M := by
    intro γ P u hu hubImpl
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ValuationCondition X.α0 (arithmeticActionInProof_3 γ' β) ∧
        ∃ u' ∈ R, arithmeticActionInProof_3 γ P u = arithmeticActionInProof_3 γ' β u' := by
      by_contra hcon
      exact hubImpl ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', hMemUnivPi_3, he⟩ := this
    have hExpLeMul_5 : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : specInProof θ i k (arithmeticActionInProof_3 γ P) u = specInProof θ i k (arithmeticActionInProof_3 γ' β) u' := by
      simp only [specInProof, he]
    rw [e1, specIdentity_53 X hi hk hik θ hbrImpl hθ β (hZeroGe_2 β) γ' (hγs β hExpLeMul_5) hg' (rInclusion hMemUnivPi_3)]
    exact hPowEqHbound β hExpLeMul_5 u' hMemUnivPi_3
  have hUnivGtGood := algebraMapEqPull X 𝓑 hIdealCondition hov valueEqZero_27 hV0 hcov (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike (hov hAevalEqDFunLike hAddBound_15.1) (hγs hAevalEqDFunLike hAddBound_15)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g hAevalEqDFunLike q0‖ ≤ M := by
    intro q0 hq0Impl
    by_contra hlt
    push Not at hlt
    have hQExpansionIdentity : ({0} ∪ eeImpl '' notInPrime X.α0 𝓑 (arithmeticActionInProof_3 (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (hUnivGtGood.image eeImpl)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g hAevalEqDFunLike) ⁻¹' Set.Ioi M) :=
      (hgd hAevalEqDFunLike hAddBound_15).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨q2Impl, ⟨hMemUnivPi_5, hMemUnivPi_4⟩, hMemUnivPi_2⟩ :=
      (hQExpansionIdentity.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, hq0Impl, hlt⟩
    have hInlDistinct_2 : q2Impl ≠ 0 := fun h => hMemUnivPi_2 (Or.inl h)
    set primrecGtUnpair := Function.Periodic.invQParam 1 q2Impl with periodicInvQParam
    have he : eeImpl primrecGtUnpair = q2Impl := by
      rw [periodicIdentity_3]
      exact Function.Periodic.qParam_right_inv one_ne_zero hInlDistinct_2
    have hu2 : primrecGtUnpair ∈ HsInProof := by
      show 0 < primrecGtUnpair.im
      rw [periodicInvQParam, Function.Periodic.im_invQParam]
      have h1 : ‖q2Impl‖ < 1 := by simpa [mem_ball, dist_zero_right] using hMemUnivPi_5
      have h2 : 0 < ‖q2Impl‖ := norm_pos_iff.2 hInlDistinct_2
      have h3 : Real.log ‖q2Impl‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have hNotInPrimeEqInr : primrecGtUnpair ∉ notInPrime X.α0 𝓑 (arithmeticActionInProof_3 (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike) := fun h => hMemUnivPi_2 (Or.inr ⟨primrecGtUnpair, h, he⟩)
    have hb := hMemUnivPi (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike primrecGtUnpair hu2 hNotInPrimeEqInr
    rw [← hgeImpl hAevalEqDFunLike hAddBound_15 primrecGtUnpair hu2, he] at hb
    exact absurd hMemUnivPi_4 (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd hAevalEqDFunLike hAddBound_15) (closedBall_subset_ball hr1 (hq hAevalEqDFunLike hAddBound_15)) (fun q hq => hball q hq)
  set κ : ℂ := g hAevalEqDFunLike (q hAevalEqDFunLike) with hκ
  have hEqnIdentity : ∀ u ∈ HsInProof, specInProof θ i k (arithmeticActionInProof_3 (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike) u = κ := by
    intro u hu
    rw [← hgeImpl hAevalEqDFunLike hAddBound_15 u hu]
    exact hconst (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu)
  let F : (Fin n → ℂ) → ℂ := fun z => polynomialInProof_2 θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (univInProof_16 n) := (polynomialGt_5 θ i k).sub_const κ
  have h0 : ∀ u ∈ HsInProof, F (X.α0.β u) = 0 := by
    refine ((hγs hAevalEqDFunLike hAddBound_15) F hF).1 fun u hu => ?_
    show specInProof θ i k (arithmeticActionInProof_3 (hZeroGe_2 hAevalEqDFunLike) hAevalEqDFunLike) u - κ = 0
    rw [hEqnIdentity u hu, sub_self]
  obtain ⟨⟨gcdInProof_2, colIdentityMemValuationSubring, -, hg1, e1, he1, hx1⟩, -⟩ := maxSynthPendingDepthInProof_9 n X i hi
  have h1 : ∀ u ∈ HsInProof, specInProof θ i k (arithmeticActionInProof_3 gcdInProof_2 colIdentityMemValuationSubring) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have heiImpl : 1 ≤ colIdentityMemValuationSubring.e i := by
    have h := congrFun hx1 0
    simp only [overInProof_3, sNeMass, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have h0Impl : colIdentityMemValuationSubring.e i = 0 := by omega
    rw [h0Impl] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := specBound_2 θ i k gcdInProof_2 colIdentityMemValuationSubring
  have hValueNonneg_22 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ HsInProof := by simp [HsInProof, hy]
      have := hK heiImpl _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, hValueNonneg_22, sub_zero] at this
  exact this

end

end JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory
