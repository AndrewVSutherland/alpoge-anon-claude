import Mathlib
import P.EllipticTranscendence.ModularGroupAction.IffHu
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

open Metric Topology Filter
open scoped MatrixGroups

def PointSubmoduleCondition {n : ℕ} (X : IndepCondition n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : PowerSeriesCoeffCondition X.C α ∧ ValuationCondition X.α0 α), (fun u => α u i) '' HsInProof

theorem notCountable_2 {O : Set ℂ} (hO : IsOpen O) (hNeInProof : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO hNeInProof
  exact hx2 hx1

theorem continuousOnGt_6 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (i : Fin n) :
    ContinuousOn (fun u => arithmeticActionInProof_3 γ P u i) HsInProof :=
  fun u hu => ((differentiableAt_pi.1 (differentiableAtArithmeticAction γ P hu) i).continuousAt).continuousWithinAt

theorem algebraMapEqW_6 (w : ℂ) : algebraMapInProof_7 1 w = w := by simp [algebraMapInProof_7]

theorem ballSubsetClosure (interiorInProof_3 : JInvariantUnlikelyIntersections.P.NumberFieldCondition_12) {n : ℕ} (X : IndepCondition n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (hz0Impl : z0 ∈ HsInProof) (hK : z0 ∈ closure (PointSubmoduleCondition X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (PointSubmoduleCondition X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, hoverImpl, hcov, hsurj⟩ := interiorInProof_3 n X.C i hi z0 hz0Impl
  obtain ⟨b, hbUImpl, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have hValuationCondition_2 : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : PowerSeriesCoeffCondition X.C α ∧ ValuationCondition X.α0 α),
      (fun u => α u i) '' HsInProof := hbUImpl
  obtain ⟨α, ⟨hα, hgood⟩, hHgoodMemIUnion⟩ := Set.mem_iUnion₂.1 hValuationCondition_2
  obtain ⟨u1, hu1, rfl⟩ := hHgoodMemIUnion
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := HsInProof ∩ (fun u => arithmeticActionInProof_3 γ P u i) ⁻¹' ball z0 ρ with hN
  have hNo : IsOpen N :=
    (continuousOnGt_6 γ P i).isOpen_inter_preimage JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2 isOpen_ball
  have hMemPreimageIdentity : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have hCompInProof_9 := arithmeticActionEqCountable γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u i = z0} with hO
  have hCountableEqNotCountable : ¬ O.Countable := by
    intro hc
    apply notCountable_2 hNo ⟨u1, hMemPreimageIdentity⟩
    refine (hc.union hCompInProof_9).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have hptImpl : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      arithmeticActionInProof_3 γ P u = arithmeticActionImpl γ' (β.β u') := by
    intro u hu
    have huH : u ∈ HsInProof := hu.1.1
    have hNeInProof : arithmeticActionInProof_3 γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (arithmeticActionInProof_3 γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (ballInProof_3 γ P huH)
    · show ballInProof (arithmeticActionImpl γ (P.β u)) ∈ X.C.V
      rw [JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.arithmeticActionIdentity_47 JInvariantUnlikelyIntersections.J.mulIdentityOfReal γ
        (fun k => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 hNeInProof)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => arithmeticActionInProof_3 m.2 m.1.1
  have hA : ∀ m, PowerSeriesCoeffCondition X.C (A m) := fun m => ⟨m.2, m.1.1, hoverImpl _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ HsInProof, A m v = arithmeticActionInProof_3 γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := hptImpl u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', rInclusion hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hCountableEqNotCountable (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ HsInProof, A m v = arithmeticActionInProof_3 γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick hMonomialIdentity using hex
  have hc := JInvariantUnlikelyIntersections.I.valuationConditionCountable n X.C X.α0 (arithmeticActionInProof_3 γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ hgood
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (hMonomialIdentity u hu).2)
  obtain ⟨u, hUMemO, hgu⟩ : ∃ u ∈ O, ValuationCondition X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (arithmeticActionInProof_3 γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ ValuationCondition X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact hCountableEqNotCountable (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, hvImpl, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : PowerSeriesCoeffCondition X.C α ∧ ValuationCondition X.α0 α), (fun u => α u i) '' HsInProof
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, hvImpl, ?_⟩
    show algebraMapInProof_7 ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(hMonomialIdentity u hUMemO).1, hvw]
    exact algebraMapEqW_6 w

theorem zMemInterior (interiorInProof_3 : JInvariantUnlikelyIntersections.P.NumberFieldCondition_12) {n : ℕ} (X : IndepCondition n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ HsInProof) (hK : z ∈ closure (PointSubmoduleCondition X i)) : z ∈ interior (closure (PointSubmoduleCondition X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := ballSubsetClosure interiorInProof_3 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

namespace JInvariantUnlikelyIntersections.I

open JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

theorem closureInterior (interiorInProof_3 : JInvariantUnlikelyIntersections.P.NumberFieldCondition_12) : countInProof := by
  intro n X i hi
  show HsInProof ⊆ closure (PointSubmoduleCondition X i)
  have hsub : closure (interior (closure (PointSubmoduleCondition X i))) ∩ HsInProof ⊆ interior (closure (PointSubmoduleCondition X i)) := by
    rintro z ⟨hz, hHsizeIdentity_2⟩
    exact zMemInterior interiorInProof_3 X hi hHsizeIdentity_2
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ HsInProof := by
    show 0 < Complex.I.im
    simp
  have hHsizeIdentity_2 : X.α0.β Complex.I i ∈ HsInProof := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem _ hI i
  have hzUImpl : X.α0.β Complex.I i ∈ PointSubmoduleCondition X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : PowerSeriesCoeffCondition X.C α ∧ ValuationCondition X.α0 α), (fun u => α u i) '' HsInProof
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨overInProof_17 X.C X.α0 X.hoverImpl, valuationCondition_14 X.α0⟩, Complex.I, hI, rfl⟩
  have hNeInProof : (HsInProof ∩ interior (closure (PointSubmoduleCondition X i))).Nonempty :=
    ⟨_, hHsizeIdentity_2, zMemInterior interiorInProof_3 X hi hHsizeIdentity_2 (subset_closure hzUImpl)⟩
  exact (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isPreconnectedInProof.subset_of_closure_inter_subset isOpen_interior hNeInProof
    hsub).trans interior_subset

end JInvariantUnlikelyIntersections.I

