module

public import P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import P.Framework.PointHyperplaneModels.ModelAxioms.Coord

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]
theorem xEqY_35 {x y : X} (hx : radius x ^ 2 ≤ conePairing x y) (hy : radius y ^ 2 ≤ conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [RadialMetricAction.integrableOnEqIoi x y, dist_nonneg (x := x) (y := y)])

variable [IsCompleteCAT0 X]
theorem powIdentity_79 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  have h := RadialMetricAction.integrableOnEqIoi x (x ⊞₂ y)
  rw [RadialMetricAction.distIdentity_4, RadialMetricAction.powEqMatrix] at h
  linarith

theorem expandEq {x y z : X} (hx : conePairing x (y ⊞₂ z) ≤ conePairing x y + conePairing x z)
    (hy : conePairing y (x ⊞₂ z) ≤ conePairing y x + conePairing y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine xEqY_35 ?_ ?_ <;> linarith [matrixBound (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), matrixBound x y z,
    matrixBound (x ⊞₂ (y ⊞₂ z)) x z, powIdentity_79 x (y ⊞₂ z), matrixBound y x (y ⊞₂ z), powIdentity_79 y z,
    matrixBound z x (y ⊞₂ z), matrixBound z y z, matrixEqPow z, powEqMatrix x (y ⊞₂ z), powEqMatrix y z,
    powEqMatrix y (x ⊞₂ z), powEqMatrix x z,
    matrixIdentity x y, matrixIdentity x z, matrixIdentity y z, matrixIdentity (x ⊞₂ (y ⊞₂ z)) x, matrixIdentity (x ⊞₂ (y ⊞₂ z)) y,
    matrixIdentity (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  (Q : SubDegLowFlagData a)

def sNeMass : ℝ := radius (Q.F (e p 0)) ^ 2

private theorem continuousContinuousEq (g : eventuallyFixingGL p) (z w : M.F) : a.smul g (z ⊞₂ w) = a.smul g z ⊞₂ a.smul g w :=
  coneIdentity _ _ z w


theorem powIdentity_12 {d : FpSpace p} (hd : d ≠ 0) : radius (Q.F d) ^ 2 = sNeMass Q := by
  obtain ⟨g, hg, -⟩ := atTopIdentity (B := ⊥) (d := d) (by simpa using hd)
  rw [sNeMass, ← hg, ← Q.subgroupZMod_4 g _ (valueNeZero_3 0)]
  exact congrArg (· ^ 2) (coneIdentity_4 _ _ _)

theorem valueNonneg_95 {u v : FpSpace p} (hu : u ≠ 0) (hvImpl : v ≠ 0) : 0 ≤ conePairing (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ aevalNeIdeal u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.smulEq c u fun hc => hvImpl (by simp [hc]), RadialMetricAction.matrixEqPow]
    positivity
  obtain ⟨g, h0, h1⟩ := algebraMapEqMatrixDependent hu huv
  rw [← h0, ← h1, ← Q.subgroupZMod_4 g _ (valueNeZero_3 0), ← Q.subgroupZMod_4 g _ (valueNeZero_3 1), matrixIdentity]
  exact ((matrixIdentity_20 _ _ _ _).trans Q.hMatrixEqZero).ge

theorem flat {u v : FpSpace p} (hvImpl : v ≠ 0) (hu : u ∉ aevalNeIdeal v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := algebraMapEqMatrixDependent hvImpl hu
  have := congrArg (a.smul g) Q.addIdentity_9
  rwa [continuousContinuousEq, continuousContinuousEq, Q.subgroupZMod_4 g _ fun h => by simpa using congrArg (coordFunctional p 0) h,
    Q.subgroupZMod_4 g _ (valueNeZero_3 1), Q.subgroupZMod_4 g _ (valueNeZero_3 0),
    map_add, h0, h1] at this

inductive BotStepLinesCases : submoduleAddSubmonoid p → M.F → Prop
  | bot : BotStepLinesCases ⊥ 0
  | step {B x d} : BotStepLinesCases B x → d ∉ B → BotStepLinesCases (aevalNeIdeal d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : submoduleAddSubmonoid p} {x y ξ : M.F} {d : FpSpace p}
theorem dNeZero (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem cardNeZero (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : ∃ x, BotStepLinesCases Q B x :=
  submoduleFgIffFiniteDimensional (P := fun D => ∃ x, BotStepLinesCases Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace BotStepLinesCases
theorem fin (h : BotStepLinesCases Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : BotStepLinesCases Q B x) (g : eventuallyFixingGL p) : BotStepLinesCases Q (B.map g.1.toLinearMap) (a.smul g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.smul g 0 = 0 from coneEqZero _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, continuousContinuousEq,
      Q.subgroupZMod_4 g d (dNeZero hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, hWLeD⟩ := mem_map.1 hm; rwa [← g.1.injective hWLeD])

theorem isLocalRingIdentity (h : BotStepLinesCases Q B x) {g : eventuallyFixingGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.smul g x = x := by
  induction h with
  | bot => exact coneEqZero _ _
  | @step B x d h hd ih =>
    rw [continuousContinuousEq, Q.subgroupZMod_4 g d (dNeZero hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem finrankBound_24 (h : BotStepLinesCases Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ conePairing ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrankIdentity_9 hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (dNeZero hd),
      ih fun w hw => ht w (mem_sup_right hw), matrixBound ξ (Q.F d) x]

theorem valueNonneg_140 (h : BotStepLinesCases Q B x) (hd : d ≠ 0) : 0 ≤ conePairing (Q.F d) x := by
  simpa using h.finrankBound_24 fun w _ hw => valueNonneg_95 Q hd hw

variable (hQ : Q.AtTopHQCondition)
include hQ
theorem supportIdentity (h : BotStepLinesCases Q B x) (hd : d ∉ B) : conePairing (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.valueNonneg_140 (dNeZero hd))
  obtain ⟨g, hg, hfarImpl⟩ := atTopIdentity hd
  rw [← hg, ← Q.subgroupZMod_4 g _ (valueNeZero_3 0), ← Action.xIdentity_9 (a := a) (x := x), ← mul_inv_cancel g,
    Action.mulIdentity_47]
  exact (matrixIdentity_20 _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [hfarImpl] with n hn using (h.map g⁻¹).isLocalRingIdentity hn

theorem powEqFinrank (h : BotStepLinesCases Q B x) : radius x ^ 2 = sNeMass Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [powEqMatrix, ih, powIdentity_12 Q (dNeZero hd), h.supportIdentity hQ hd, finrankIdentity_9 hd]
    ring

theorem swap {u v : FpSpace p} (h : BotStepLinesCases Q C x) (hu : u ∉ C) (hvImpl : v ∉ aevalNeIdeal u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := dNeZero hu
  have hv0Impl := dNeZero hvImpl
  apply expandEq
  · rw [(h.step hu).supportIdentity hQ hvImpl]
    linarith [valueNonneg_95 Q hv0Impl hu0, h.valueNonneg_140 hv0Impl]
  · rw [(h.step fun hElimInrEqZMod => hvImpl (mem_sup_right hElimInrEqZMod)).supportIdentity hQ (uNotMem hu hvImpl)]
    linarith [valueNonneg_95 Q hu0 hv0Impl, h.valueNonneg_140 hu0]

private theorem xEqY_62 (h : BotStepLinesCases Q B x) (lines : ∀ u ∈ B, u ≠ 0 → sNeMass Q ≤ conePairing x (Q.F u))
    (h' : BotStepLinesCases Q B y) :
    x = y := by
  have := h'.finrankBound_24 lines
  exact xEqY_35 (by rwa [h.powEqFinrank hQ]) (by rwa [h'.powEqFinrank hQ])

theorem finrankZModMem (h : BotStepLinesCases Q B x) : ∀ d ∈ B, d ≠ 0 → sNeMass Q ≤ conePairing x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, BotStepLinesCases Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      sNeMass Q ≤ conePairing x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h hvImpl =>
  have := h.fin
  have hv0Impl := dNeZero hvImpl
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrankIdentity_9 hvImpl]
    linarith
  have expLeS : ∀ u Y, u ≠ 0 → sNeMass Q ≤ conePairing Y (Q.F w) → sNeMass Q ≤ conePairing (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [matrixIdentity] at hY ⊢
    linarith [matrixBound (Q.F w) (Q.F u) Y, valueNonneg_95 Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact expLeS v x hv0Impl (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases ht0Impl : t = 0
  · rw [ht0Impl, add_zero, Q.smulEq r v hr, matrixIdentity, powIdentity_79, powIdentity_12 Q hv0Impl]
    linarith [h.valueNonneg_140 hv0Impl]
  by_cases hle : B ≤ aevalNeIdeal t
  · have hB : B = aevalNeIdeal t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := xEqY_62 hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [boxEqTop] using BotStepLinesCases.bot.step (Q := Q) (d := t) (by simpa using ht0Impl))
    rw [hx, ← Q.smulEq r v hr,
      ← flat Q ht0Impl fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      matrixIdentity, powIdentity_79, powIdentity_12 Q hw0]
    linarith [valueNonneg_95 Q hw0 ht0Impl]
  obtain ⟨w', hNotLeIffExists_3, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := isHomogeneousIffClosure hwt
  have hConstantCoeffEqZero : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := linearMapEqB hNotLeIffExists_3 hConstantCoeffEqZero
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have hDerivativeEqPos : w' ∉ D := fun hm => hConstantCoeffEqZero (mem_inf.1 hm).2
  have rationalInProof_3 : v ∉ D := fun hm => hvImpl (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := cardNeZero Q D
  rw [xEqY_62 hQ h (ih _ hlt h rfl) (hsup ▸ hz.step hDerivativeEqPos), hz.swap hQ hDerivativeEqPos (by rwa [hsup])]
  refine expLeS w' _ (dNeZero hDerivativeEqPos) (ih _ ?_ (hz.step rationalInProof_3) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrankIdentity_9 rationalInProof_3, ← finrankIdentity_14 hNotLeIffExists_3 hConstantCoeffEqZero]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem isomorphicImpl (h : BotStepLinesCases Q B x) (h' : BotStepLinesCases Q B y) : x = y :=
  xEqY_62 hQ h (h.finrankZModMem hQ) h'

end BotStepLinesCases

end ArithmeticProofFramework.ResidueGeometry.Top
