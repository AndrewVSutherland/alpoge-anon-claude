import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.RelativeInequalityAt
import P.TranscendenceValuations.NumberFieldDescent.BindAlgebraTensorAlgEquiv

set_option autoImplicit false
noncomputable section
namespace SmallPointsDescent.MapBindKerTheory
end SmallPointsDescent.MapBindKerTheory
namespace SmallPointsDescentNumberField.MapBindKerTheory
open SmallPointsDescent SmallPointsDescent.MapBindKerTheory
variable [matrixInProof_40]
open MvPolynomial SmallPointsDescentNumberField.M
open UniformBoundedness (subringInProof_4)
open EffectiveElimination.C (vEqZero)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : MatrixIsHomogeneousCondition) (σ : submoduleInProof_7 M κ δ) (b : Fin σ.s → K)

theorem algebraMapIdentity_212 (P : subringInProof_4 (κ + 1) K) : detIsHomogeneous (map (algebraMap K L) P) = map (algebraMap K L) (detIsHomogeneous P) := by
  rw [detIsHomogeneous, detIsHomogeneous, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem subIdentity_30 (P : subringInProof_4 (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [submoduleInProof_7.π, submoduleInProof_7.π, inlGtInr, inlGtInr, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem isHomogeneousIdentity {N d : ℕ} (u : matrixInProof_7 N d → Fin σ.s) : vEqZero ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (vEqZero (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem specIffTop {P : subringInProof_4 M K} {Q} (e : Q = map (algebraMap K L) P) : σ.SubalgebraCondition (algebraMap K L ∘ b) Q ↔ σ.SubalgebraCondition b P := by
  simp only [e, submoduleInProof_7.SubalgebraCondition, isHomogeneousIdentity fr, algebraMapIdentity_212, ← map_bind₁, rootsIffNatDegree]
theorem bindEqAlgebraMap (P : subringInProof_4 M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => isHomogeneousIdentity fr σ b _)
theorem elimDistinct (h : σ.filterInProof_5 (algebraMap K L ∘ b)) : σ.filterInProof_5 b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  vanishingIdealEqIdeal := (asIdealIffValuation_2 (L := L) (by rw [← algebraMapIdentity_212, ← isHomogeneousIdentity fr]; exact h.vanishingIdealEqIdeal)).irreducible
  del := (specIffTop fr σ b (map_X _ _).symm).not.1 h.del
  isTranscendenceBasisEqTrdeg j := rootsIffNatDegree (L := L).1 (by simpa only [map_sub, map_mul, map_X, isHomogeneousIdentity fr, algebraMapIdentity_212] using h.isTranscendenceBasisEqTrdeg j)
  on := (specIffTop fr σ b (by rw [← bindEqAlgebraMap fr, ← subIdentity_30, ← isHomogeneousIdentity fr])).1 h.on
  eq i := (specIffTop fr σ b (by rw [← bindEqAlgebraMap fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← subIdentity_30, ← subIdentity_30, ← isHomogeneousIdentity fr, ← isHomogeneousIdentity fr])).1 (h.eq i)
  off := (specIffTop fr σ b (by rw [← bindEqAlgebraMap fr, map_mul (map _), map_X, ← subIdentity_30, ← isHomogeneousIdentity fr])).not.1 h.off
  submoduleFgSpanIffFgSpanFinset i := (specIffTop fr σ b (by simp only [submoduleInProof_7.subalgebraMatrix, submoduleInProof_7.F, map_sub, map_pow, map_sum, map_mul, map_X, isHomogeneousIdentity fr])).1 (h.submoduleFgSpanIffFgSpanFinset i)
theorem aMemIntermediateField : IdealMvPolynomialCondition_8 := fun M κ δ σ Ω _ _ β differentiableOnIdentity => by
  have h := elimDistinct fr σ β (differentiableOnIdentity (AlgebraicClosure Ω))
  have p := h.vanishingIdealEqIdeal.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (psImpl (detIsHomogeneous (σ.H β)) fun i => detIsHomogeneous (σ.A β i)), ⟨fun _ => hom, fun _ _ => ringHomIffBind_2⟩, fun L _ _ => ?_,
    algebraicIndependentMemAdjoin p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.isTranscendenceBasisEqTrdeg,
    fun P => algebraMapIdentity_18 p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (ringHomIffBind_2 ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.submoduleFgSpanIffFgSpanFinset i)⟩
  · rw [ringHomIdentity_4, ← algebraMapIdentity_212, ← isHomogeneousIdentity fr]
    refine isPrimeIffEval (elimDistinct (L := AlgebraicClosure L) fr σ _ ?_).vanishingIdealEqIdeal.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact differentiableOnIdentity _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [submoduleInProof_7.SubalgebraCondition, bind₁_X_right]

end SmallPointsDescentNumberField.MapBindKerTheory
