module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_5
open MvPolynomial

namespace CastLEProdNonnegTheory
variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def imLmEqReLm (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem intermediateFieldEqTop_9 (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (imLmEqReLm S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem aevalIdentity_314 (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (imLmEqReLm S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem subtypeAevalIdentity {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.AevalCondition o ξ) :
    S.ω.AevalCondition o (imLmEqReLm S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((aevalIdentity_314 S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def restrictImpl {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem restrictIdentity_5 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (restrictImpl S D hD x : Ω) = D x := rfl

theorem valueIdentity_10 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.value a o (imLmEqReLm S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.value a o ξ D := by
  simp only [LogForms.value, IntermediateField.coe_sum, IntermediateField.coe_mul, aevalIdentity_314, hD]
  rfl

theorem valueIdentity_15 {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.SrcCompatAevalIffTgtData ξ)
    (ho : S.ω.AevalCondition o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.homogeneousRestrictScalars D P a = S.ω.value a o ξ D := by
  rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hP ho]
  rfl

end CastLEProdNonnegTheory

open CastLEProdNonnegTheory in
theorem submoduleMembership_91 (hCK : CharZeroMvPolynomialCondition_19) (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.AevalCondition o ξ) (hP : P.SrcCompatAevalIffTgtData ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.homogeneousRestrictScalars D P = e s)
    (hspanImpl : ∀ D : Derivation S.E Ω Ω, S.homogeneousRestrictScalars D P = ∑ s, S.homogeneousRestrictScalars D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.homogeneousRestrictScalars D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with hLogIdentity_4
  have hHomogeneousIdentity_3 := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (imLmEqReLm S ξ)
    (subtypeAevalIdentity S ho) (intermediateFieldEqTop_9 S ξ)).1
  obtain ⟨m, f, hf⟩ := hHomogeneousIdentity_3
  refine ⟨m, f, fun j => ?_, fun D hD hkill => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [valueIdentity_15 S hP ho, ← valueIdentity_10 S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := restrictImpl S D hD
    choose DsImpl hDs using he
    have hwe : ∀ s a, ((S.ω.value a o (imLmEqReLm S ξ) (restrictImpl S (DsImpl s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (valueIdentity_10 S (DsImpl s) _ (fun _ => rfl) a o).trans
        ((valueIdentity_15 S hP ho (DsImpl s) a).symm.trans (congrFun (hDs s).2 a))
    have hstat : DerivationIntegralIdentityCondition (fun (D : Derivation S.E K K) a => S.ω.value a o (imLmEqReLm S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := Ω) U
      have hDU : ∀ b, ((D' (S.ω.value b o (imLmEqReLm S ξ) U) : K) : Ω) = D (S.homogeneousRestrictScalars U' P b) := by
        intro b
        rw [restrictIdentity_5, valueIdentity_10 S U' U (fun x => (hU' x).symm) b o, valueIdentity_15 S hP ho]
      refine ⟨∑ s, D' (S.ω.value (σ s) o (imLmEqReLm S ξ) U) • restrictImpl S (DsImpl s) (hDs s).1, funext fun a => ?_⟩
      have hlinImpl := congrFun (map_sum (CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o (imLmEqReLm S ξ))
        (fun s => D' (S.ω.value (σ s) o (imLmEqReLm S ξ) U) • restrictImpl S (DsImpl s) (hDs s).1) Finset.univ) a
      simp only [map_smul, CorollariesLogCotangentCondition_3.derivationEqValue, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hlinImpl
      have hspImpl := congrFun (hspanImpl U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hspImpl
      apply Subtype.ext
      calc ((D' (S.ω.value a o (imLmEqReLm S ξ) U) : K) : Ω) = D (S.homogeneousRestrictScalars U' P a) := hDU a
        _ = D (∑ s, S.homogeneousRestrictScalars U' P (σ s) * e s a) := by rw [hspImpl]
        _ = ∑ s, D (S.homogeneousRestrictScalars U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, hkill, mul_comm]
        _ = _ := by
          beta_reduce
          rw [hlinImpl, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, hDU, hwe]
    have hmem := (hf fun a => S.ω.value a o (imLmEqReLm S ξ) D').1 ⟨D', hstat, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [valueIdentity_15 S hP ho, ← valueIdentity_10 S D D' (fun _ => rfl) a o, ← hca]
    rfl

end Corollaries.LogCotangent.GCondition_5
