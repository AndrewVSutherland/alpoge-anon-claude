import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.AlgebraicIndependenceCount.Gen2

set_option autoImplicit false
noncomputable section
namespace UniformPoints.AddOneMulCardSetTheory.S
open MvPolynomial Set

theorem uniformPoints_50 (iso : UniformPoints.S.ContainsSpecialLinearCardCondition_2) : UniformPoints.S.MvPolynomialTotalDegreeCondition_31 := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, evalEqFderiv T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, adjoinEqTop⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => aevalNeEval T I t h
    refine (encard_le_encard fun p m => ?_).trans ((logLeFinrank Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := existsFiniteDimensionalFinrank ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((zeroLocusIff p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((zeroLocusIff p _).1 z)).imp (zeroLocusIff p A).2 (zeroLocusIff p B).2
end UniformPoints.AddOneMulCardSetTheory.S
