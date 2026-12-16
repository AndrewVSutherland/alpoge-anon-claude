import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def InrInlCondition_2 (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem InrInlCondition_2.symm {X Y : Module.End ℂ S} (h : InrInlCondition_2 X Y) : InrInlCondition_2 Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section kahlerInProof_5
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure EndAdjCommKahlerData (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, InrInlCondition_2 (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  hMulIdentity_5 : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, InrInlCondition_2 (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure EndFinFiniteDimensionalKahlerData (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  completionIdentity : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def StrictMonoTendstoCondition (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure EndAdjAntiKahlerData (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, InrInlCondition_2 (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  hAddEqZero : ∀ i j, e' i * e' j + e' j * e' i = 0
  aevalIff_3 : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure InnerHasSumRangeKahlerData (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure EndDownSqrtKahlerData (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end kahlerInProof_5

def NormedAddCommGroupInnerProduct_21 : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), InnerHasSumRangeKahlerData co

def NormedAddCommGroupInnerProduct_25 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), InnerHasSumRangeKahlerData co →
  Function.Injective co ∧ (∃ c c' π, EndDownSqrtKahlerData co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def NormedAddCommGroupInnerProduct_16 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), InnerHasSumRangeKahlerData co → EndDownSqrtKahlerData co c c' π → EndAdjCommKahlerData c c' π

def NormedAddCommGroupInnerProduct_23 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), InnerHasSumRangeKahlerData co → EndDownSqrtKahlerData co c c' π → EndFinFiniteDimensionalKahlerData c c' π

def NormedAddCommGroupInnerProduct_19 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), InnerHasSumRangeKahlerData co → EndDownSqrtKahlerData co c c' π → StrictMonoTendstoCondition c

def NormedAddCommGroupInnerProduct : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), InnerHasSumRangeKahlerData co → EndDownSqrtKahlerData co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def NormedAddCommGroupInnerProduct_22 : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), EndAdjAntiKahlerData e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def NormedAddCommGroupInnerProduct_20 : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  EndAdjCommKahlerData c c' π → EndFinFiniteDimensionalKahlerData c c' π → StrictMonoTendstoCondition c → InrInlCondition_2 Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure ConeFintypeDecEqLabelData where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  hValueNonneg_12 : 0 ≤ γ
  adj : InrInlCondition_2 D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  kahlerInProof : InrInlCondition_2 H H
  kahlerInProof_4 : InrInlCondition_2 G G
  split : H + (D * D' + D' * D) * G = 1
  hMulEqZero_2 : D * H = 0
  hMulEqZero_4 : D' * H = 0
  HD : H * D = 0
  hMulEqZero_3 : H * D' = 0
  subgroupSubalgebra : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  completionIdentity : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def NormedAddCommGroupInnerProduct_9 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  InrInlCondition_2 D D' → D * D = 0 → InrInlCondition_2 π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : ConeFintypeDecEqLabelData S, h.D = D ∧ h.D' = D'

def valuationLeOne (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure EndAdjPsqKahlerData (D D' P P' : Module.End ℂ S) : Prop where
  adj : InrInlCondition_2 D D'
  sq : D * D = 0
  kahlerInProof_2 : InrInlCondition_2 P P'
  Psq : P * P = 0
  sq' : D' * D' = 0
  hMulEqZero_5 : P' * P' = 0
  MvPolynomialDerivationCarrier : D * P + P * D = 0
  hAddEqZero_8 : D * P' + P' * D = 0
  hAddEqZero_5 : D' * P + P * D' = 0
  hAddEqZero_7 : D' * P' + P' * D' = 0
  relativeInequalityAtDet : P * P' + P' * P = D * D' + D' * D

structure RenamingRangeImageCondition (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : InrInlCondition_2 x x'
  normal : Commute x x'
  kahlerInProof_3 : InrInlCondition_2 A A'
  rangeNatDegree_2 : Commute D x
  commuteInProof_51 : Commute D' x'
  MvPolynomialCarrier_2 : Commute P' x
  commuteInProof_48 : Commute P x'
  singleIdentity_29 : A = P * x - x * P
  hMulIdentity_8 : A' = x' * P' - P' * x'
  hMulEqZero_6 : A * A = 0
  hMulEqZero_8 : A' * A' = 0

structure EndKahlerShiftKahlerData (h h₁ : ConeFintypeDecEqLabelData S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : EndAdjPsqKahlerData h.D h.D' P P'
  shift : RenamingRangeImageCondition h.D h.D' P P' x x' A A'
  algebraMapIdentity_36 : h₁.D = h.D + A
  hAddIdentity_5 : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * valuationLeOne h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * valuationLeOne h.D h.D' u

def ConeFintypeDecEqLabelData.matrixGeneralLinearGroup (h : ConeFintypeDecEqLabelData S) : ConeFintypeDecEqLabelData S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  hValueNonneg_12 := h.hValueNonneg_12
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  kahlerInProof := h.kahlerInProof
  kahlerInProof_4 := h.kahlerInProof_4
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  hMulEqZero_2 := h.hMulEqZero_4
  hMulEqZero_4 := h.hMulEqZero_2
  HD := h.hMulEqZero_3
  hMulEqZero_3 := h.HD
  subgroupSubalgebra := h.subgroupSubalgebra
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  completionIdentity := fun u => by rw [add_comm]; exact h.completionIdentity u

theorem EndKahlerShiftKahlerData.matrixGeneralLinearGroup {h h₁ : ConeFintypeDecEqLabelData S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ) :
    EndKahlerShiftKahlerData h.matrixGeneralLinearGroup h₁.matrixGeneralLinearGroup P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.kahlerInProof_2.symm, N.kahler.hMulEqZero_5, N.kahler.sq, N.kahler.Psq,
    N.kahler.hAddEqZero_7, N.kahler.hAddEqZero_5, N.kahler.hAddEqZero_8, N.kahler.MvPolynomialDerivationCarrier, by
      rw [add_comm, N.kahler.relativeInequalityAtDet, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.kahlerInProof_3.symm,
    N.shift.commuteInProof_51.neg_right, N.shift.rangeNatDegree_2.neg_right, N.shift.commuteInProof_48.neg_right, N.shift.MvPolynomialCarrier_2.neg_right,
    by rw [N.shift.hMulIdentity_8]; noncomm_ring, by rw [N.shift.singleIdentity_29]; noncomm_ring, N.shift.hMulEqZero_8, N.shift.hMulEqZero_6⟩
  algebraMapIdentity_36 := N.hAddIdentity_5
  hAddIdentity_5 := N.algebraMapIdentity_36
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [valuationLeOne, ConeFintypeDecEqLabelData.matrixGeneralLinearGroup] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [valuationLeOne, ConeFintypeDecEqLabelData.matrixGeneralLinearGroup] at this ⊢; linarith

def ConeFintypeDecEqLabelData.term (h : ConeFintypeDecEqLabelData S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def BoxCondition (h h₁ : ConeFintypeDecEqLabelData S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def NormedAddCommGroupInnerProduct_4 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConeFintypeDecEqLabelData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    valuationLeOne h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def NormedAddCommGroupInnerProduct_15 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConeFintypeDecEqLabelData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → BoxCondition h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def NormedAddCommGroupInnerProduct_13 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConeFintypeDecEqLabelData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → BoxCondition h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def supportMemIdeal (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def NormedAddCommGroupInnerProduct_18 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConeFintypeDecEqLabelData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  BoxCondition h h₁ A β w → BoxCondition h.matrixGeneralLinearGroup h₁.matrixGeneralLinearGroup A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * valuationLeOne h.D h.D' v * valuationLeOne h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', supportMemIdeal (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end SmoothHypersurfaces.Hodge
