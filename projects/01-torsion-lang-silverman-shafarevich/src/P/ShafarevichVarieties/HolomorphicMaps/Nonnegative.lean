import P.ShafarevichVarieties.HolomorphicMaps.Val
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.hMap_55
open xNeZeroIsHomogeneousXNotMem
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem nonnegativeInProof {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ matrixInProof_140 x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (xNeZeroIsHomogeneousXNotMem.aIdentity x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := xNeZeroIsHomogeneousXNotMem.fderivIdentity one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [matrixInProof_140, matrixInProof]

theorem pullPosSemidef (h : p y ≠ 0) : (finiteDimensionalAdjoin p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => starEqMatrix_3 _ _ _, fun w => ?_⟩
  have := nonnegativeInProof h (fderiv ℂ p y (star w))
  rwa [centerInvariant, star_star] at this

theorem pullIdentity {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (finiteDimensionalAdjoin p' y') = finiteDimensionalAdjoin p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := centerInvariant p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, xNeZeroIsHomogeneousXNotMem.fderivIdentity s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem mvPolynomialEqAeval (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (contDiffAtIdentity p) y ∧
    ∀ j k, isPullbackSpec k (fun z => contDiffAtIdentity p z j) y = finiteDimensionalAdjoin p y j k ∧ primrecGtEncode k (fun z => contDiffAtIdentity p z j) y = primrecGtEncode j (fun z => contDiffAtIdentity p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(matrixIdentity_680 a b (analyticAtInProof_15 a j) k).1, ?_⟩⟩
  · simp only [contDiffAtIdentity, div_eq_mul_inv]
    exact (contDiffAtGtMatrix_4 (contDiffAtInProof_7 a) (contDiffAtInProof_7 (analyticAtInProof_15 a j))).mul ((contDiffAtGtMatrix_4 (contDiffAtInProof_7 a) (contDiffAtInProof_7 a)).inv (matrixPos_6 b).ne')
  · refine (matrixIdentity_680 a b (analyticAtInProof_15 a j) k).2.trans (Eq.trans ?_ (matrixIdentity_680 a b (analyticAtInProof_15 a k) j).2.symm)
    rw [ddImpl a j k, mul_comm]
end ProjectiveVarieties.Hodge.hMap_55

namespace ProjectiveVarieties.Hodge
open hMap_55 in
theorem etaleCoordinatesSourceMap_3 : SubmoduleZModSourceData → ConeIsCompactCondition → SubmonoidTraceCondition_2 := fun o cl n N Z e h => by
  have k : ∀ x (c : EtaleCoordinates n Z.M), SourceChartAtCondition c → x ∈ c.source → ∃ q, SourceAnalyticAtCondition e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, valuationStrictBound o l a b⟩
  choose P Q using fun x => k x _ (Z.differentiableAtGtTop x) (mem_chart_source _ x)
  refine ⟨fun x => finiteDimensionalAdjoin (P x) (chartAt (E n) x x), fun x => ⟨pullPosSemidef (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : pullToP (fun x => finiteDimensionalAdjoin (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] finiteDimensionalAdjoin q := TendstoFilterCondition.fIdentity_9 l.2.1 ((hMap_55.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := starIdentity o cl a (Q z)
    unfold pullToP
    rw [TendstoFilterCondition.toPEqChartAt a.2.1, c.left_inv a.2.1]
    exact pullIdentity (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (analyticAtGtPolynomial o a.1 (Z.differentiableAtGtTop z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact hMap_55.mvPolynomialEqAeval a.2.1 a.2.2.1
end ProjectiveVarieties.Hodge
