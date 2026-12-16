module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem intervalIntegrableGtPoly (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => polyInProof η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (polyInProof η (fun j => (ψ j : ℝ)) s) := by
    unfold polyInProof
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (polyInProof η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [polyInProof]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem SubalgebraGamPrimitiveElementData.valuationSubringEqLog {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) : ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p = Real.log Q := by
  obtain ⟨ToRToRIdentityCondition, hQp⟩ : ∃ ToRToRIdentityCondition : Nat.Primes, (ToRToRIdentityCondition : ℕ) = Q := ⟨⟨Q, R.primeInProof_3⟩, rfl⟩
  subst hQp
  have : Fact (ToRToRIdentityCondition : ℕ).Prime := ⟨ToRToRIdentityCondition.2⟩
  have hgood : ValuationCondition L ToRToRIdentityCondition := R.hNumberFieldDivisibility
  have hfin : Finite (𝓞 L →+* AlgebraicClosureZMod ToRToRIdentityCondition) := by
    apply Nat.finite_of_card_ne_zero
    rw [cardEqFinrank_2 (L := L) (ToRToRIdentityCondition : ℕ) R.hNumberFieldDivisibility]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* AlgebraicClosureZMod ToRToRIdentityCondition) := Fintype.ofFinite _
  have hD : (Fintype.card subalgebraInProof.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis subalgebraInProof.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.valuationSubringInProof_42.card = Fintype.card subalgebraInProof.w.D := by
    rw [← Module.finrank_eq_card_basis subalgebraInProof.w.b, ← cardEqFinrank_2 (L := L) (ToRToRIdentityCondition : ℕ) R.hNumberFieldDivisibility,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨ToRToRIdentityCondition, ι⟩, hgood⟩ : valuationSubringInProof L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = ToRToRIdentityCondition := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have htermImpl : ∀ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p = Real.log (ToRToRIdentityCondition : ℕ) / Fintype.card subalgebraInProof.w.D := by
    intro p hp
    simp only [Ext.logCard, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl htermImpl, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem SubalgebraGamPrimitiveElementData.subalgebraEqRexp {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B}
    {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ} (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) :
    ∑ ν : Fin subalgebraInProof.N, rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) = ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log subalgebraInProof.x) := fun ν τ =>
    intervalIntegrableGtPoly subalgebraInProof.η (subalgebraInProof.ψ ν τ) (subalgebraInProof.start ν) (subalgebraInProof.num ν) (subalgebraInProof.hNumBound ν τ) _ _
  have hb : ∀ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b),
        ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u * Real.exp (-u) := by
    intro b
    unfold rexpInProof
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [QuantitativeNeZeroStartScData.repEqZero, univFilter_10, Finset.sum_mul]
  calc ∑ ν : Fin subalgebraInProof.N, rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin subalgebraInProof.N,
          ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u * Real.exp (-u) := by
        simp only [rexpInProof, SubalgebraGamPrimitiveElementData.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b),
          ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem SubalgebraGamPrimitiveElementData.existsSubmoduleExpIdentity_4 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) :
    ∃ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb := by
  have := subalgebraInProof.neZeroInProof
  obtain ⟨E, J, -, hE, -⟩ := finsuppIdentity ((R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end ArtinLSeries
