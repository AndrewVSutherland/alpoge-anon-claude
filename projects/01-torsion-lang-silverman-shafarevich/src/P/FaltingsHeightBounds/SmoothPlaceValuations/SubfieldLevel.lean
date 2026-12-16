module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : AlgebraicClosureCarrier}

public theorem CharZeroCondition_2.mono (h : CharZeroCondition_2 s v K π) (le : K' ≤ K) (hπ : algebraMap AlgebraicClosureCarrier F π ∈ K') : CharZeroCondition_2 s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem constLevel (h : ArithmeticCondition_4 s v) : AlgebraMapCondition_9 s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem algHomOfId (h : AlgebraMapCondition_9 s v) : LeadInlCarrier s v (AlgHom.id AlgebraicClosureCarrier F) (Algebra.ofId AlgebraicClosureCarrier F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem hvFull : ArithmeticAbelianHeightsCondition_230 := by
  classical
  intro K₀ hC hU F _ _ s v v' S C hvImpl hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := hvImpl.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.dualInProof_19 s).1.level (insert π₁ (insert π₂ C))
  have lv := un AlgebraicClosureCarrier s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set AlgebraicClosureCarrier) ∪ algebraMap AlgebraicClosureCarrier AlgebraicClosureCarrier '' L₀) = L at lv
  have hLe_70 : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, ArithmeticCondition_4 s u → (S : Set F) ⊆ K → CharZeroCondition_2 s u K ρ → ρ ∈ L →
      CharZeroCondition_2 s u (Subfield.closure (S ∪ algebraMap AlgebraicClosureCarrier F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := constLevel hu
    have e : filterInProof_3 u (Algebra.ofId AlgebraicClosureCarrier F) = s.v := Valuation.ext hu.const
    refine (hC F AlgebraicClosureCarrier F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap AlgebraicClosureCarrier F)
      (Subfield.closure (K ∪ algebraMap AlgebraicClosureCarrier F '' L₀))) _ L ρ π
      (algHomOfId w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨hLe_70 hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨hLe_70 hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key hvImpl s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end Arithmetic.AbelianHeights.SmoothPlaces
