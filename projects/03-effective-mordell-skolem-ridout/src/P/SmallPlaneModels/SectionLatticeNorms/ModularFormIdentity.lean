module
public import P.SmallPlaneModels.SectionLatticeNorms.FrameCarrier
public import P.SmallPlaneModels.SectionLatticeNorms.LogPos2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem prodIdentity_74 {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem modularFormIdentity_7 (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.transcendentalEqFinrank ≤ n → LinearIndependent F b → (∀ a, η.AddSubmonoidTotalDegreeCondition D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.aevalIdentityTrace (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.modularFormInProof_2 k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, hCm⟩ := matrixEqAdd_21 m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb hbdImpl hFinrankIdentity
  have hreg : ∀ a, η.RelIndexCondition (η.triv k (b a)) := fun a => (hbdImpl a).1
  let A : Matrix (Frame.FrameCarrier m n D) (Fin m) F :=
    Matrix.of fun p a => η.modularFormInProof_2 k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.linearIndependentGtModularForm hn hbdImpl hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have hByIdentity_48 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := hFinrankIdentity (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prodIdentity_74] at h
  obtain ⟨I, M, hCoeffEqMulPos, hM⟩ := hCm F (Frame.FrameCarrier m n D) A H hH hind hByIdentity_48
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.modularFormIdentity_3 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [hCoeffEqMulPos, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end Arithmetic.CurveReduction
