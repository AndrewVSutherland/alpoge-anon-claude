import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.RootIfPos
set_option autoImplicit false

namespace ProjectiveVarieties.C
open SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank ProjectiveVarieties.E ProjectiveVarieties.E.ModelClosedConditionCondition_2
namespace ModelClosedConditionCondition_2
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem elimConditionIff_2 (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    ElimCondition_2 k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ ElimCondition_2 k y τ π z Ξ t := by
  have a : ∀ h u, oneLeValuation (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (oneLeValuation τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨expIdentity_5 φ τ π (t h), fun u => lieLeNorm φ (Ξ h u)⟩
  have b : ∀ s x : K, projectiveVarieties_3 ![φ s] (φ x) = φ (projectiveVarieties_3 ![s] x) := fun s x => (congrArg (projectiveVarieties_3 · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (oneMemPow φ ![s] x)
  exact and_congr (evalEqFderiv φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (evalEqFderiv φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (projectiveVarieties_3 ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem existsMvPolynomialAeval_2 (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end ModelClosedConditionCondition_2
open ModelClosedConditionCondition_2

theorem mapNeZeroRootMap : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_21 := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', hyInProof_2, t', π', h1, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => algebraMapIdentity_47 φ (h6Impl i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => algebraMapIdentity_47 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => algebraMapIdentity_47 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => algebraMapIdentity_47 φ ((h8Impl h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ powerSeriesCoeff_13 using fun h u => algebraMapIdentity_47 φ ((h8Impl h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = hyInProof_2 := _root_.funext fun h => _root_.funext (powerSeriesCoeff_13 h)
    choose v hvImpl using fun l i => existsElimIdentityMapDiv φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (hvImpl l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (adjoinIffSubmodule φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (isHomogeneousEqEval φ).1 (h5 I), fun i => ⟨n0.1 (h6Impl i).1, (isHomogeneousEqEval φ).1 (h6Impl i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (isHomogeneousEqEval φ).1 (h7 l).2.1, (pNeNatDegree φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (isHomogeneousEqEval φ).1 ((h8Impl h).1 u), fun a i => ⟨(isHomogeneousEqEval φ).1 ((h8Impl h).2 a i).1,
        (existsMvPolynomialAeval_2 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((h8Impl h).2 a i).2⟩⟩, (elimConditionIff_2 φ y τ π z Ξ t).1 h9Impl⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (adjoinIffSubmodule φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (isHomogeneousEqEval φ).2 (h5 I), fun i => ⟨n0.2 (h6Impl i).1, (isHomogeneousEqEval φ).2 (h6Impl i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (isHomogeneousEqEval φ).2 (h7 l).2.1, (pNeNatDegree φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (isHomogeneousEqEval φ).2 ((h8Impl h).1 u), fun a i => ⟨(isHomogeneousEqEval φ).2 ((h8Impl h).2 a i).1,
        (existsMvPolynomialAeval_2 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((h8Impl h).2 a i).2⟩⟩, (elimConditionIff_2 φ y τ π z Ξ t).2 h9Impl⟩

end ProjectiveVarieties.C
