import Mathlib

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.CharZeroValuationSubringCondition_2.FiniteOfFiniteTypeOfIsJacobsonRingTheory

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem jLeRingHom_2 [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (hJImpl : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, argumentInProof_8⟩ := Ideal.exists_le_maximal J hJImpl
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (argumentInProof_8 hx)
  simp [RingHom.mem_ker, this]

end Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.CharZeroValuationSubringCondition_2.FiniteOfFiniteTypeOfIsJacobsonRingTheory
