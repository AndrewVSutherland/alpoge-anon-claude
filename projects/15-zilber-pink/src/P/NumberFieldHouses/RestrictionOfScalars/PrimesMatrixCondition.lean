import P.NumberFieldHouses.RestrictionOfScalars.PrimesMatrix

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

theorem primesMatrixCondition (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.RangeStepCondition y) :
    B.MatrixCondition_4 ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepIdentity := v.isLUB_realizeFiltration y.shiftByNegFirstMoment (L2Filtration.rangeNatAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.shiftByNegFirstMoment).pt.1 ≤ (v.realizeFiltration y.shiftByNegFirstMoment).pt.1
  set N := (v.realizeFiltration y.shiftByNegFirstMoment).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.hGrpOverIdentity_2 ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.grpOver ℓ |>.monotone ?_)
    have ht : mvPolynomialFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolynomialFractionRing]
    rw [ht]
    exact (SubmoduleSystem.Sub.matrixLeS _ _ S).trans_eq (SubmoduleSystem.Sub.matrixEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.shiftByNegFirstMoment.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneInProof (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepIdentity.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepIdentity
  have h2 := (SubmoduleSystem.Sub.galoisConnectionSub_2 (funcGtCardIdentity ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm
