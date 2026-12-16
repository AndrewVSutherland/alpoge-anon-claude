module

public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem zModEqA_3 {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem artinLSeriesEqInl (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    ArtinLSeries.isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [ArtinLSeries.isClosedLe, univFilter_16]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem inlNotMem (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ univFilter_16 σ₁ σ₀ := by
  simp [univFilter_16]

def equivOfBijective_6 (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), inlNotMem k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [univFilter_16])⟩

end ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory
