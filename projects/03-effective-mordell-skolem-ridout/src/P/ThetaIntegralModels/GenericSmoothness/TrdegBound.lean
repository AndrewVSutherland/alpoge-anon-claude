module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

private theorem subalgebraMemMapMem_2 (a : CharZeroDerivationRankGermData g M) : algebraMapExp M a ∈ subalgebraInProof_38 g M :=
  Subalgebra.mem_map.mpr ⟨expInProof_5 M a, expMembership_3 M a, rfl⟩

private theorem evalMembership_12 (p : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ) :
    eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M) p ∈ subalgebraInProof_38 g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (subalgebraMemMapMem_2 a)

private theorem isIntegralCardCarrier (i : P.CardCarrier) : IsIntegral (subalgebraInProof_38 g M) (P.cardCarrier i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨algebraMapExp M a, subalgebraMemMapMem_2 a⟩ : subalgebraInProof_38 g M))
  | inr y =>
    obtain ⟨q, hq, hq0Impl⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)).codRestrict (subalgebraInProof_38 g M)
      evalMembership_12
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq0Impl

private theorem aevalMembership_46 (G : MvPolynomial P.CardCarrier ℤ) : aeval P.cardCarrier G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem subalgebraBound_25 : subalgebraInProof_38 g M ≤ P.ring := P.hAdjoinBound

end GenRootAlgebraMapWeightedData

theorem GenRootAlgebraMapWeightedData.trdegLeCard (htrImpl : TrdegCardCondition g M) (P : GenRootAlgebraMapWeightedData g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (arithmeticAbelianHeights_4 g) := by
  set S := subalgebraInProof_38 g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)) :=
    IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (subalgebraSubalgebraOpens g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.subalgebraBound_25).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] FractionRingSubalgebraOpensCarrier g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (FractionRingSubalgebraOpensCarrier g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.isIntegralCardCarrier)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact htrImpl

theorem GenRootAlgebraMapWeightedData.trdegBound_2 (htrImpl : TrdegCardCondition g M) (P : GenRootAlgebraMapWeightedData g M) :
    Algebra.trdeg ℤ (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) ≤ Fintype.card (arithmeticAbelianHeights_4 g) := by
  refine (ciSup_le' fun s => ?_).trans (P.trdegLeCard htrImpl)
  let f : (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g :=
    Ideal.kerLiftAlg (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3 := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aevalMembership_46 G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end Arithmetic.AbelianHeights
