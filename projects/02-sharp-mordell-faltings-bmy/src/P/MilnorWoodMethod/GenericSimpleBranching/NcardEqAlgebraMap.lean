import P.MilnorWoodMethod.GenericSimpleBranching.TrdegLeNcard

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem ncardEqAlgebraMap (avImpl : MvPolynomialTotalDegreeCondition_8) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (subalgebraInProof_23 (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := trdegLeNcard e ψ hψ
  obtain ⟨a, ha⟩ := existsMvPolynomialRingHom K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, htrImpl, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, NeZeroEvenEvenActionData e K₀ y → NeZeroEvenEvenActionData e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have hspanImpl := submoduleEqSubalgebra (hle _ h₁) (ringHomKer_9 (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine avImpl ι A e K₀ K₁ {w | w ∈ subalgebraInProof_23 (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ NeZeroEvenEvenActionData e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (htrImpl.trans_lt (by exact_mod_cast hδ))
    (by rw [hspanImpl, rankIdentity_4 hr]) (by rw [hspanImpl, hsup]) ?_
  rw [hspanImpl]
  exact subalgebraIffAlgebraMap_2.2 ⟨β, hβ⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
