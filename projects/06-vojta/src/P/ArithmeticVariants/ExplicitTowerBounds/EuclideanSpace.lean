import P.ArithmeticVariants.ExplicitTowerBounds.FiniteDimensionalFinrankCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_3

namespace NumberFieldIsIntegralCondition

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]

def euclideanSpace_4 (A : Subalgebra F E) (Ω : Finset E) : A →ₗ[F] (Ω → F) :=
  LinearMap.pi fun i : Ω => (Algebra.trace F E).comp ((LinearMap.mulLeft F (i : E)).comp A.val.toLinearMap)

theorem injectiveEuclideanSpace_2 (A : Subalgebra F E) (Ω : Finset E)
    (hspanImpl : Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E)) :
    Function.Injective (euclideanSpace_4 A Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra hNeInProof
  have ha0 : (a : E) ≠ 0 := fun h => hNeInProof (Subtype.ext h)
  have hzeroImpl : ∀ b ∈ Submodule.span F (Ω : Set E), Algebra.trace F E (b * a) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ha ⟨x, hx⟩
      simpa [euclideanSpace_4] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hinv : (a : E)⁻¹ ∈ A :=
    Subalgebra.inv_mem_of_algebraic A (Algebra.IsAlgebraic.isAlgebraic (R := F) (a : E))
  have h1 := hzeroImpl _ (hspanImpl hinv)
  rw [inv_mul_cancel₀ ha0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
  exact (Module.finrank_pos (R := F) (M := E)).ne' (by exact_mod_cast h1)

end NumberFieldIsIntegralCondition

open NumberFieldIsIntegralCondition in
theorem hspanLinearMap : NumberFieldIsIntegralCondition := by
  intro F E γ _ _ _ _ _ A Ω _ hspanImpl
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (euclideanSpace_4 A Ω)
    (LinearMap.ker_eq_bot.mpr (injectiveEuclideanSpace_2 A Ω hspanImpl))
  classical
  refine ⟨fun ω => if h : ω ∈ Ω then (L (Pi.single ⟨ω, h⟩ 1) : E) else 0, fun z hz => ?_⟩
  funext k
  have hk : (⟨z k, hz k⟩ : A) = L (euclideanSpace_4 A Ω ⟨z k, hz k⟩) := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hE := congrArg (fun a : A => (a : E)) hk
  simp only at hE
  have hsum : euclideanSpace_4 A Ω ⟨z k, hz k⟩ = ∑ i, euclideanSpace_4 A Ω ⟨z k, hz k⟩ i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hE, hsum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SetLike.val_smul, Pi.smul_apply]
  beta_reduce
  simp only [i.2, ↓reduceDIte]
  rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  rfl

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
