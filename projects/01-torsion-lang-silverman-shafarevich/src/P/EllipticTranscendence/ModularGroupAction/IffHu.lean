import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

open Metric Topology Filter
open scoped MatrixGroups

theorem denNeZero (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have himImpl := congrArg Complex.im h
  have hreImpl := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at himImpl hreImpl
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 himImpl with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at hreImpl
  have hd : g 1 1 = 0 := by exact_mod_cast hreImpl
  have hdetImpl := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at hdetImpl
  simp at hdetImpl

theorem algebraMapMembership_16 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) : algebraMapInProof_7 g z ∈ HsInProof := by
  have h : algebraMapInProof_7 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane g ⟨z, hz⟩
  show 0 < (algebraMapInProof_7 g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem zEqW_3 (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ HsInProof) (hw : w ∈ HsInProof) (h : algebraMapInProof_7 g z = algebraMapInProof_7 g w) :
    z = w := by
  have h1 : algebraMapInProof_7 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane g ⟨z, hz⟩
  have h2 : algebraMapInProof_7 g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem differentiableAtAlgebraMap (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) : DifferentiableAt ℂ (algebraMapInProof_7 g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (denNeZero g hz)

theorem arithmeticActionMembership {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ univInProof_16 n) :
    arithmeticActionImpl γ z ∈ univInProof_16 n :=
  Set.mem_univ_pi.2 fun k => algebraMapMembership_16 (γ k) (Set.mem_univ_pi.1 hz k)

theorem differentiableOnArithmeticAction {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (arithmeticActionImpl γ) (univInProof_16 n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (differentiableAtAlgebraMap (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem differentiableInProof_4 : Differentiable ℂ eeImpl := fun u => by unfold eeImpl; fun_prop

theorem differentiableAtGt_6 {n : ℕ} (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (eeImpl u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (eeImpl u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (differentiableInProof_4 u))

theorem differentiableAtArithmeticAction {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) :
    DifferentiableAt ℂ (arithmeticActionInProof_3 γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (differentiableAtAlgebraMap (γ k) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k)).comp u (differentiableAtGt_6 P hu k)

theorem ballInProof_3 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) :
    arithmeticActionInProof_3 γ P u ∈ univInProof_16 n :=
  Set.mem_univ_pi.2 fun k => algebraMapMembership_16 (γ k) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k)

theorem differentiableOnGt_2 {n : ℕ} {C : MvPolynomialPolynomialConstBallData n} {α : ℂ → Fin n → ℂ} (hα : PowerSeriesCoeffCondition C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univInProof_16 n)) :
    DifferentiableOn ℂ (fun u => F (α u)) HsInProof := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (differentiableAtArithmeticAction γ P hu).differentiableWithinAt)
    (fun u hu => ballInProof_3 γ P hu)

theorem valueEqZero_483 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f HsInProof) {T : Set ℂ}
    (hT : T ⊆ HsInProof) (isPreconnectedInProof_12 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ HsInProof, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ HsInProof ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact isPreconnectedInProof_12 ((JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.countableIdentity_3 f hf p hp hfp).mono hsub)

theorem valueEqZero_936 {n : ℕ} {C : MvPolynomialPolynomialConstBallData n} {α α' : ℂ → Fin n → ℂ} (hα' : PowerSeriesCoeffCondition C α')
    (hI : ¬ (α '' HsInProof ∩ α' '' HsInProof).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (univInProof_16 n)) (h : ∀ u ∈ HsInProof, F (α u) = 0) :
    ∀ u ∈ HsInProof, F (α' u) = 0 := by
  refine valueEqZero_483 (differentiableOnGt_2 hα' hF) (T := {u | u ∈ HsInProof ∧ α' u ∈ α '' HsInProof})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, hvImpl, hValuationEqOne_3⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, hvImpl, hValuationEqOne_3⟩, rfl⟩
  · rintro u ⟨_, v, hvImpl, hvu⟩
    rw [← hvu]
    exact h v hvImpl

theorem arithmeticActionEqCountable {n : ℕ} {C : MvPolynomialPolynomialConstBallData n} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u i = z}.Countable := by
  by_cases hNeInProof : {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hNeInProof]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := hNeInProof
  have hex : ∃ p ∈ HsInProof, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.countableIdentity_3 (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((differentiableAtGt_6 P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, hDistLeO⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact zEqW_3 (γ i) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu i)
      (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu0 i) (hDistLeO.trans hz.symm)

theorem countableInProof_13 {n : ℕ} {C : MvPolynomialPolynomialConstBallData n} {α : ℂ → Fin n → ℂ} (hα : PowerSeriesCoeffCondition C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ HsInProof ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u = z} ⊆ {u | u ∈ HsInProof ∧ arithmeticActionInProof_3 γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (arithmeticActionEqCountable γ P hP hi (z i)).mono hsub

theorem algebraMapIdentity_380 (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    algebraMapInProof_7 (g * ModularGroup.T ^ m) z = algebraMapInProof_7 g (z + m) := by
  simp only [algebraMapInProof_7, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem arithmeticActionIdentity_109 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (u : ℂ) :
    arithmeticActionInProof_3 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = arithmeticActionInProof_3 γ P (u + 1) := by
  funext k
  show algebraMapInProof_7 (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = algebraMapInProof_7 (γ k) (P.β (u + 1) k)
  rw [algebraMapIdentity_380, cardCharZero.addIdentity_289]
  push_cast
  rfl

end JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

namespace JInvariantUnlikelyIntersections.I

open JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory

theorem hICountable : CountableValuationConditionCondition := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' HsInProof ∩ α '' HsInProof).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (univInProof_16 n) →
      ((∀ u ∈ HsInProof, F (α u) = 0) ↔ ∀ u ∈ HsInProof, F (α' u) = 0) :=
    fun F hF => ⟨valueEqZero_936 hα' hI F hF, valueEqZero_936 hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem countableCondition_6 : CountableCondition_3 := fun _ _ _ hα hS z => countableInProof_13 hα hS z

theorem valuationConditionCountable : ValuationConditionCountableCondition := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO hMonomialIdentity
  have hT : ∀ m ∈ {m : ι | ¬ ValuationCondition α0 (A m)}, {u | u ∈ HsInProof ∧ α u ∈ A m '' HsInProof}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (hICountable n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => countableInProof_13 hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have hWcImpl : (⋃ z ∈ W, {u | u ∈ HsInProof ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => countableInProof_13 hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ ValuationCondition α0 (A m)}, {u | u ∈ HsInProof ∧ α u ∈ A m '' HsInProof}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (hWcImpl.union hBc).mono ?_
  rintro u ⟨hUMemO, hu⟩
  by_cases hElimInrIdentity : α u ∈ W
  · exact Or.inl (Set.mem_biUnion hElimInrIdentity ⟨hO hUMemO, rfl⟩)
  · have hUnivGtGood : ¬ ValuationCondition α0 (A (pick u)) := hu.resolve_left hElimInrIdentity
    obtain ⟨v, hvImpl, hvu⟩ := hMonomialIdentity u hUMemO hElimInrIdentity
    exact Or.inr (Set.mem_biUnion (x := pick u) hUnivGtGood ⟨hO hUMemO, v, hvImpl, hvu⟩)

theorem hFDifferentiableOn : ValuationConditionArithmeticAction_2 := by
  intro n α0 γ α hα hMemInsertSelfIdentity α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (arithmeticActionImpl γ z)) (univInProof_16 n) :=
    hF.comp (differentiableOnArithmeticAction γ) (fun z hz => arithmeticActionMembership γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (hMemInsertSelfIdentity F hF)

theorem iffHu : ValuationConditionArithmeticAction := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ HsInProof := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [arithmeticActionIdentity_109, sub_add_cancel] at this
  · intro h1 u hu
    rw [arithmeticActionIdentity_109]
    have hu' : u + 1 ∈ HsInProof := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end JInvariantUnlikelyIntersections.I
