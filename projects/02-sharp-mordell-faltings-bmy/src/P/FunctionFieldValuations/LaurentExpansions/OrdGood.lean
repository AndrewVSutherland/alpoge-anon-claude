import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.UltraproductFunctionFields.StatementEqProofType

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module Polynomial Height
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition

namespace ParamHiTheory

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : valuationSubringInProof K L} {y : Fin m → valuationSubringInProof K L} {τ : L}
    {T : Finset (ValuationAlgebraMapNatTraceDualData K L)} {h h' : ℝ} (H : NumberFieldRangeCondition_2 g x y τ T N h) (le : h ≤ h') : NumberFieldRangeCondition_2 g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem charpolyIff {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end ParamHiTheory
open ParamHiTheory

theorem haveIAlgebraMap (h : ValuationSubringData_3) : LaurentExpansions.mvPolynomialMatrix := by
  intro g m hyp Φ₀ ν ν' s r k reduceInProof pos presImpl
  let Φ : WeilFamily := ⟨Φ₀, ν, ν', s, r, k, reduceInProof, pos, presImpl⟩
  obtain ⟨N, hN⟩ := h.boundedDegree_65 Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.valuationSubringInProof_59 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.valuationSubringInProof_82 N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, aMemIntermediateField, top, low, size, aevalMemSubmodule, normLeC, e⟩ := h.valuationSubringInProof_77 Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (aMemIntermediateField.genusImpl.trans hg) top aMemIntermediateField.matrixInProof_15 low
  have polynomialUniv : ∀ τ, x.valuationIdentity τ = 1 → ∀ c ≤ max c₁ c₂,
      NumberFieldRangeCondition_2 g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, analyticAtInProof, hl⟩ := h.valuationSubringInProof_55 K L Φ d S x τ _ _ hτ (size τ hτ) aevalMemSubmodule normLeC
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.valuationSubringInProof_74 K L E g m _ _ Φ.k N x y τ T a b l pos (SubringMapsCondition.ParamHiTheory.evalIffFilter aevalMemSubmodule.1) (SubringMapsCondition.ParamHiTheory.evalIffFilter normLeC.1) analyticAtInProof
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, mulEqCard⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord mulEqCard⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I g0Impl hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.uniformCondition_6 K L F P ι m x y u f aMemIntermediateField hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.valuationIdentity (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.valuationIdentityIdentity, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (charpolyIff ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (charpolyIff ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord aMemIntermediateField.matrixInProof_15 two
      (fun i => (root _).1 ((charpolyIff ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (polynomialUniv _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, valuationBound_4⟩ := h.valuationSubringInProof_72 K L F P ι m x y j I aMemIntermediateField hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ g0Impl deg ring aMemIntermediateField.matrixInProof_15 valuationBound_4 good (polynomialUniv τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end Arithmetic.FunctionFieldValuations.LaurentExpansions
