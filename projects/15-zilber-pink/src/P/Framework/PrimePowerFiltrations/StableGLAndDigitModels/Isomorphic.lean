module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [IsCompleteCAT0 X] in
theorem xEqY_60 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, conePairing z x = conePairing z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, integrableOnEqIoi x y, matrixEqPow x, matrixEqPow y, matrixIdentity x y]

private theorem foldrSum_2 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (foldrSum_2 zero add l fun i hi => h i (by simp [hi]))

theorem spanMembership_4 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (boxSum s u) (∑ i ∈ s, c i) := by
  simpa only [boxSum, Finset.sum_map_toList] using
    foldrSum_2 zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem grpOverIdentity_6 {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {K : Set X} (hK : IsClosedConvexNonempty K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (grpOver u N) = grpOver (fun i => f (u i)) N := by
  have : IsCompleteCAT0 K := hK.iccHaveI
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have hvImpl := kMembershipRangeGt _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f hvImpl.symm).trans (kMembershipRangeGt _ _ _ h0 h1 hi)

structure CharZeroCondition_2 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  lowIdentity : ∀ z ∈ P, conePairing z x = φ z
  topInProof : ∃ x' ∈ P, ∀ z ∈ P, conePairing z x' = -φ z

namespace CharZeroCondition_2
theorem lamEqFinrankIdentity (h : CharZeroCondition_2 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData x x' z := by
  obtain ⟨x', hx', e'⟩ := h.topInProof
  have h1 := h.lowIdentity x h.mem
  have h2 := e' x h.mem
  refine ⟨x', valueEqZero_68 ((pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).mp ?_)
    (by linarith [matrixEqPow x]), fun z hz => ?_⟩
  · linarith [matrixEqPow x, matrixEqPow x', h.lowIdentity x' hx', e' x' hx', matrixIdentity x x']
  simp [RadialMetricAction.IdealIndRenameBindData, h.lowIdentity z hz, e' z hz]

omit [IsCompleteCAT0 X] in
theorem matrixGt_52 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) :
    CharZeroCondition_2 P n fun z => conePairing z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [IsCompleteCAT0 X] in
theorem matrixGt_55 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) :
    CharZeroCondition_2 P n' fun z => -conePairing z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [IsCompleteCAT0 X] in
theorem congr (h : CharZeroCondition_2 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : CharZeroCondition_2 P x ψ :=
  let ⟨x', hx', e'⟩ := h.topInProof
  ⟨h.mem, fun z hz => (h.lowIdentity z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [IsCompleteCAT0 X] in
theorem isomorphicImpl (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  xEqY_60 h.mem h'.mem fun z hz => by rw [h.lowIdentity z hz, h'.lowIdentity z hz, e z hz]

theorem matrixBound (h : CharZeroCondition_2 P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    conePairing z (u ⊞₂ x) = conePairing z u + conePairing z x :=
  let ⟨_, ho, hp⟩ := h.lamEqFinrankIdentity
  (hp u hu).matrixBound ho (hp z hz)

theorem elimInProof (h : CharZeroCondition_2 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.lamEqFinrankIdentity
  (hp u hu).elimInProof ho (hp u' hu')

theorem grpOverIdentity_13 (h : CharZeroCondition_2 P x φ) {v : ℕ → X} (hvImpl : ∀ i, v i ∈ P) (N : ℕ) :
    grpOver v N ⊞₂ x = grpOver (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.lamEqFinrankIdentity
  grpOverIdentity_6 (isClosedProjIdentity ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => IdealIndRenameBindData.distBound ho ha hb)
    (fun i => hp _ (hvImpl i)) N

variable (hP : SmulBoxSpanDisjointUnionRightData P)
include hP
theorem aevalIff : CharZeroCondition_2 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => matrixEqZero z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : CharZeroCondition_2 P x φ) (c : ℝ≥0) : CharZeroCondition_2 P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.topInProof
  ⟨hP.smul c x h.mem, fun z hz => by rw [matrixIdentity_2, h.lowIdentity z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [matrixIdentity_2, e' z hz, mul_neg]⟩

theorem box (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) : CharZeroCondition_2 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.topInProof
  obtain ⟨y', hy', e'⟩ := h'.topInProof
  have g' : CharZeroCondition_2 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.lowIdentity z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.matrixBound h.mem hz, h.lowIdentity z hz, h'.lowIdentity z hz]
  · rw [g'.matrixBound hx' hz, e z hz, e' z hz, neg_add]

theorem spanInProof {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, CharZeroCondition_2 P (v i) (χ i)) : CharZeroCondition_2 P (boxSum s v) fun z => ∑ i ∈ s, χ i z :=
  (spanMembership_4 (r := fun x (φ : X → ℝ) => CharZeroCondition_2 P x φ) (CharZeroCondition_2.aevalIff hP)
    (fun _ _ _ _ a b => CharZeroCondition_2.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem subMembership {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) (α : ℝ) :
    CharZeroCondition_2 P (subMembership n n' α) fun z => α * conePairing z n := by
  refine (CharZeroCondition_2.box hP (CharZeroCondition_2.smul hP (matrixGt_52 hn hn' h) α.toNNReal)
    (CharZeroCondition_2.smul hP (matrixGt_55 hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination conePairing z n * max_zero_sub_max_neg_zero_eq_self α

theorem shiftElimEq (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.elimInProof (hP.box u hu x h.mem) hu', boxMidIdentityEq (u ⊞₂ x) u', ← h.elimInProof hu' hu, boxMidIdentityEq u' u,
    h'.elimInProof (hP.box u hu u' hu') h.mem]
end CharZeroCondition_2

end ArithmeticProofFramework.ResidueGeometry
