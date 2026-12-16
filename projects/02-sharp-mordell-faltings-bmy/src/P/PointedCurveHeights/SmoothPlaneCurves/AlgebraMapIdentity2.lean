import P.PointedCurveHeights.SmoothPlaneCurves.LaurentSeriesIdentity2

noncomputable section

open scoped LaurentSeries
open MvPolynomial Matrix

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousEvalCondition_3.PrimeCharPCondition_19
open Arithmetic.MilnorWood.PlaneCurves

variable {R : Type} [CommRing R]

theorem adjugateIdentity_23 (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem pderivEqPolynomial {σ τ : Type} [Fintype σ] (P : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (i : τ) : pderiv i (aeval v P) = ∑ j, pderiv i (v j) * aeval v (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem algebraMapEqHahnSeries (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.single 0 r := by
  simp [HahnSeries.algebraMap_apply']

private theorem powerSeriesIdentity_6 (r : R) (y : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := by
  rw [algebraMapEqHahnSeries, HahnSeries.coeff_single_zero_mul]

private theorem laurentSeriesEqAlgebraMap (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (algebraMap R R⸨X⸩ r * y) =
      algebraMap R R⸨X⸩ r * LaurentSeries.derivative R y := by
  rw [algebraMapEqHahnSeries, HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_zero_mul_eq_smul,
    LinearMap.map_smul]

private theorem algebraMapEqCoeff (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) (n : ℤ) :
    ((M.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff n = (M *ᵥ fun j => (X j).coeff n) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, HahnSeries.coeff_add,
    powerSeriesIdentity_6]

private theorem aevalEqAlgebraMap_38 {A : Type} [CommRing A] [Algebra R A] (M : Matrix (Fin 3) (Fin 3) R)
    (X : Fin 3 → A) (k : Fin 3) :
    aeval X ((M.map C *ᵥ MvPolynomial.X) k) = (M.map (algebraMap R A) *ᵥ X) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem aevalIdentity_578 {A : Type} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → A) (P : SubfieldWittVectorCondition R) :
    aeval X (aeval (M.map C *ᵥ MvPolynomial.X) P) = aeval (M.map (algebraMap R A) *ᵥ X) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  exact congrArg (fun v => aeval v P) (funext fun k => aevalEqAlgebraMap_38 M X k)

private theorem pderivMvPolynomial (M : Matrix (Fin 3) (Fin 3) R) (j k : Fin 3) :
    pderiv k ((M.map C *ᵥ (MvPolynomial.X : Fin 3 → SubfieldWittVectorCondition R)) j) = C (M j k) := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]

private theorem mvPolynomialIsHomogeneous_64 (N : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    ((N.map C *ᵥ (MvPolynomial.X : Fin 3 → SubfieldWittVectorCondition R)) k).IsHomogeneous 1 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem algebraMapInProof_38 {M N : Matrix (Fin 3) (Fin 3) R} (hNM : N * M = 1)
    {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (hy : RelIndexCondition X y) :
    RelIndexCondition (M.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  obtain ⟨n, H, hH, h⟩ := hy (Mᵀ *ᵥ l) (by
    rw [← hl]
    simp only [algebraMapEqCoeff]
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
    ring)
  refine ⟨n, aeval (N.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have h1 := hH.aeval _ (mvPolynomialIsHomogeneous_64 N)
    rwa [one_mul] at h1
  · rw [aevalIdentity_578, mulVec_mulVec, ← Matrix.map_mul, hNM,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, ← h]
    congr 2
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      ← HahnSeries.single_zero_mul_eq_smul, algebraMapEqHahnSeries, ← HahnSeries.C_apply, map_add,
      map_mul]
    ring

private theorem algebraMapIdentity_280 (M : GL (Fin 3) R) (X : Fin 3 → R⸨X⸩) :
    funcGtCardIdentity (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = funcGtCardIdentity X := by
  unfold funcGtCardIdentity
  congr 1
  ext y
  constructor
  · intro hy
    have := algebraMapInProof_38 (M := (M⁻¹ : GL (Fin 3) R).1) (N := M.1) (Units.mul_inv M) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
  · exact algebraMapInProof_38 (Units.inv_mul M)

theorem algebraMapIdentity_294 (G G' : SubfieldWittVectorCondition R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩)
    (ρ : R⸨X⸩) (hb : AevalCoeffCondition G x X ρ) (M : GL (Fin 3) R) (c : Rˣ)
    (hG : G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G') :
    funcGtCardIdentity (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = funcGtCardIdentity X ∧
      ∃ ρ', AevalCoeffCondition G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ' := by
  refine ⟨algebraMapIdentity_280 M X, ?_⟩
  obtain ⟨h0, hc, hLeTransIdentity_4, hIsUnitEqBy_3, hPowIdentity_9⟩ := hb
  have evalAlgebraMapInProof_5 : aeval X G = algebraMap R R⸨X⸩ c * aeval (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) G' := by
    rw [hG, map_mul, aeval_C, aevalIdentity_578]
  have evalPderiv_4 : evalLeUniv G X = algebraMap R R⸨X⸩ c •
      ((M.1.map (algebraMap R R⸨X⸩))ᵀ *ᵥ evalLeUniv G' (M.1.map (algebraMap R R⸨X⸩) *ᵥ X)) := by
    funext k
    simp only [evalLeUniv, Pi.smul_apply, smul_eq_mul]
    rw [hG, pderiv_C_mul, pderivEqPolynomial]
    simp only [pderivMvPolynomial, map_mul, aeval_C, map_sum, aevalIdentity_578]
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rfl
  have hderImpl : (fun i => LaurentSeries.derivative R ((M.1.map (algebraMap R R⸨X⸩) *ᵥ X) i)) =
      M.1.map (algebraMap R R⸨X⸩) *ᵥ fun i => LaurentSeries.derivative R (X i) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, laurentSeriesEqAlgebraMap]
  have hdetImpl : IsUnit M.1.det := isUnit_det_of_left_inverse (Units.inv_mul M)
  refine ⟨algebraMap R R⸨X⸩ ((c : R) * M.1.det) * ρ, ?_, fun i => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h1 := congrArg (algebraMap R R⸨X⸩ (↑c⁻¹ : R) * ·) (evalAlgebraMapInProof_5.symm.trans h0)
    simpa [← mul_assoc, ← map_mul] using h1
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [algebraMapEqCoeff]
      congr 1
      funext j
      exact (hc j).1
    · rw [algebraMapEqCoeff]
      have h2 : (fun j => (X j).coeff n) = 0 := funext fun j => (hc j).2 n hn
      rw [h2, mulVec_zero]
      rfl
  · rw [powerSeriesIdentity_6, hLeTransIdentity_4 n hn, mul_zero]
  · rw [powerSeriesIdentity_6]
    exact (c.isUnit.mul hdetImpl).mul hIsUnitEqBy_3
  · rw [hderImpl, adjugateIdentity_23, hPowIdentity_9, evalPderiv_4, mulVec_smul, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
      smul_smul]
    congr 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul]
    ring

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousEvalCondition_3.PrimeCharPCondition_19
