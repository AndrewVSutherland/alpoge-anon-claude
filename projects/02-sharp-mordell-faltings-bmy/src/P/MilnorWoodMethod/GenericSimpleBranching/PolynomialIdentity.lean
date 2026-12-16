import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem polynomialIdentity_28 (cl : CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) {g k δ : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl)
    (A' : Subalgebra ℂ C.ring) (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k)
    (hcomapInProof_2 : 2 * (g + δ) ≤ k) (y : C.ring) :
    ∃ y' ∈ A', ∃ a : Fin k → ℂ, y.1 = y'.1 + ∑ j, a j • C.f j := by
  have hcomap : (A'.map C.ring.val).comap C.ring.val = A' := by
    ext z
    simp only [Subalgebra.mem_comap, Subalgebra.mem_map]
    exact ⟨fun ⟨w, hw, e⟩ => (Subtype.ext e : w = z) ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have hle : A'.map C.ring.val ≤ C.ring := fun _ ⟨w, _, e⟩ => e ▸ w.2
  obtain ⟨_, ⟨y', hy', rfl⟩, hc⟩ :=
    ((existsCastSubmatrix.2 _ g (existsCastSubmatrix.1 g C hC)).2.2.1 _ hle δ (by rw [hcomap]; exact hδ)).2 y.1 y.2
  have hsum := (cl g ℂ C hC).2.1 (y - y').1 (y - y').2 (k - 1) fun n hn => hc n (by omega)
  refine ⟨y', hy', fun j => (y - y').1.coeff (-(j : ℤ)), ?_⟩
  rw [Nat.sub_add_cancel hk, Finset.sum_range] at hsum
  rw [← hsum, Subalgebra.coe_sub, add_sub_cancel]

end Arithmetic.MilnorWood.PointedCurveAlgebra
