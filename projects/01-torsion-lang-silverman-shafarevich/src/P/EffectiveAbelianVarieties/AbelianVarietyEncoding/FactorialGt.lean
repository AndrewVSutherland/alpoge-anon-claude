import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AddSubgroup
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.NumberFieldBasisCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.ComputableDistinct

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K NumberField AckCondition

theorem factorialGt_2 {β S : ℕ → ℕ} (s : ∀ n, MatrixCondition_6 (β n) n (S n)) :
    NumberFieldFinrankCondition_51 β (fun n => (factorialInProof_12 (β n) (S n)).factorial) fun n k => ackCondition_6 (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd metricStrictBound ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) metricStrictBound
  have : NeZero (denseInProof_2 (dim A) k) := ⟨by unfold denseInProof_2 denseInProof; positivity⟩
  obtain ⟨e, he⟩ := isPrimitiveRootIffAlgebraicNumbers.1 root
  obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 A e).1
  obtain ⟨χ, hχ⟩ := (algebraMapAlgebraicNumbers K).1
  obtain ⟨_, hE, inv⟩ := (s n).singleEqMul_2 K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.spaceNeZero hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (factorialInProof_12 (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : UniformlyEncardCondition (dim A) k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).mulIdentity_79 (framesInProof (β n) k) K A e _ F d₁ d₂ hK good _
    (framesInProof (dim A) k) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, hValidSmall, classes, table⟩ := classesEqTable (X := X) algebraMapAlgebraicNumbers linearUnit
    lowInfinitePlace keyIntermediateField cover d₂ hn hK.1 ((numberFieldDiscrDivisibility K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [ackCondition_6]
  refine ⟨m, C, valid, small, hValidSmall, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.pNeEval,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
