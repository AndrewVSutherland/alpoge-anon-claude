import Mathlib.RingTheory.PowerBasis
import P.ExplicitAbelianVarieties.SearchProcedure.Below

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def polyInProof : DepSubalgebraEndDegreeDepData f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem polyIdentity_3 (x y : DepSubalgebraEndDegreeDepData f) (i : Fin (s + 1)) :
    polyInProof (x * y) i = ∑ k, x.1 i k * polyInProof y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem polyEqSingle : ∀ (n : ℕ) (h : n < s + 1), polyInProof (pNeNatDegree f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', polyIdentity_3, polyEqSingle n (by omega)]
    simp [Pi.single_apply, pNeNatDegree, matrixInProof_288, ne, Fin.ext_iff (a := i)]

private theorem polyIdentity_6 (x : DepSubalgebraEndDegreeDepData f) (i j : Fin (s + 1)) :
    polyInProof (x * pNeNatDegree f ^ j.1) i = x.1 i j := by
  rw [polyIdentity_3, polyEqSingle _ j.2]
  simp [Pi.single_apply]

private theorem injectivePoly : Function.Injective (polyInProof (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← polyIdentity_6, ← polyIdentity_6, mul_comm x, mul_comm y, polyIdentity_3, polyIdentity_3, h])

private theorem polyEqV (v : Fin (s + 1) → ℚ) : polyInProof (∑ i, v i • pNeNatDegree f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, polyEqSingle _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def valuationEqOne_4 : Module.Basis (Fin (s + 1)) ℚ (DepSubalgebraEndDegreeDepData f) :=
  .ofEquivFun (.ofBijective polyInProof ⟨injectivePoly, fun v => ⟨_, polyEqV v⟩⟩)

private theorem reprEqPoly (x : DepSubalgebraEndDegreeDepData f) (i : Fin (s + 1)) : valuationEqOne_4.repr x i = polyInProof x i := rfl

private theorem powIdentity_66 (i : Fin (s + 1)) : valuationEqOne_4 i = pNeNatDegree f ^ i.1 :=
  injectivePoly (funext fun j => by
    rw [← reprEqPoly, Module.Basis.repr_self, polyEqSingle _ i.2, Finsupp.single_eq_pi_single])

private theorem polyIdentity_2 (i : Fin (s + 1)) : polyInProof (pNeNatDegree f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (polyIdentity_6 (pNeNatDegree f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem adjoinRootEqAlgebraMap : pNeNatDegree f ^ (s + 1) = ∑ i, f i • pNeNatDegree f ^ i.1 := by
  refine (injectivePoly ((funext polyIdentity_2).trans (polyEqV fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem sumEqZero_3 (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • pNeNatDegree f ^ i.1 : DepSubalgebraEndDegreeDepData f).1 j 0 = v j :=
  congrFun (polyEqV v) j

theorem symIdentityEqX (x : DepSubalgebraEndDegreeDepData f) : symIdentity_5 (pNeNatDegree f) x = x :=
  injectivePoly (polyEqV _)

theorem subsetAdjoinIdentity {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : DepSubalgebraEndDegreeDepData f →ₐ[ℚ] A, ψ (pNeNatDegree f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (DepSubalgebraEndDegreeDepData f) := ⟨pNeNatDegree f, s + 1, valuationEqOne_4, powIdentity_66⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← polyIdentity_2]
    rfl
  have gen : powers.lift r zero (pNeNatDegree f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← symIdentityEqX x, symIdentity_5]
  simp only [map_sum, map_smul, map_pow, gen]

theorem submoduleEqLinearMap : ∃ b : Module.Basis (Fin (s + 1)) ℚ (DepSubalgebraEndDegreeDepData f), (∀ i, b i = pNeNatDegree f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨valuationEqOne_4, powIdentity_66, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, reprEqPoly, powIdentity_66, polyIdentity_6]⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
