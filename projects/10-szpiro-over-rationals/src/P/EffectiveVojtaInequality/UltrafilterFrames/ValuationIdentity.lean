module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open MvPolynomial

namespace CharZeroIntermediateFieldCondition_46

variable {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) [I.IsPrime]

abbrev FractionRingMvPolynomialCarrier_2 : Type := FractionRing (MvPolynomial (γ ⊕ σ) ℤ ⧸ I)

theorem aevalMemAdjoin {τ L S : Type} [CommRing L] [Algebra ℤ L] [SetLike S L] [SubringClass S L] (A : S) (x : τ → L)
    (hx : ∀ i, x i ∈ A) (p : MvPolynomial τ ℤ) : aeval x p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast (algebraMap ℤ L) a]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

def valuationIdentity_4 : γ ⊕ σ → FractionRingMvPolynomialCarrier_2 I :=
  fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i))

theorem aevalEqAlgebraMap_13 [Algebra ℤ (FractionRingMvPolynomialCarrier_2 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (valuationIdentity_4 I) f = algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (FractionRingMvPolynomialCarrier_2 I) (Ideal.Quotient.mk I f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast (algebraMap ℤ (FractionRingMvPolynomialCarrier_2 I)) a]
    exact (eq_intCast (((algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (FractionRingMvPolynomialCarrier_2 I)).comp
      (Ideal.Quotient.mk I)).comp C) a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X]; rfl

theorem aevalIff_57 [Algebra ℤ (FractionRingMvPolynomialCarrier_2 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) : aeval (valuationIdentity_4 I) f = 0 ↔ f ∈ I := by
  rw [aevalEqAlgebraMap_13, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem yEqFinsupp (k : FractionRingMvPolynomialCarrier_2 I) :
    ∃ p q : MvPolynomial (γ ⊕ σ) ℤ, k = aeval (valuationIdentity_4 I) p / aeval (valuationIdentity_4 I) q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) k
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨p, q, by rw [aevalEqAlgebraMap_13, aevalEqAlgebraMap_13]⟩

theorem kMemA {S : Type} [SetLike S (FractionRingMvPolynomialCarrier_2 I)] [SubfieldClass S (FractionRingMvPolynomialCarrier_2 I)] (A : S)
    (h : ∀ i, valuationIdentity_4 I i ∈ A) (k : FractionRingMvPolynomialCarrier_2 I) : k ∈ A := by
  obtain ⟨p, q, rfl⟩ := yEqFinsupp I k
  exact div_mem (aevalMemAdjoin A _ h p) (aevalMemAdjoin A _ h q)

theorem zEqAeval {K₀ : Type} [Field K₀] [CharZero K₀] (e : σ → K₀)
    (he : IntermediateField.adjoin ℚ (Set.range e) = ⊤) (z : K₀) :
    ∃ p q : MvPolynomial σ ℤ, z = aeval e p / aeval e q := by
  have hz : z ∈ IntermediateField.adjoin ℚ (Set.range e) := he ▸ IntermediateField.mem_top
  change z ∈ (IntermediateField.adjoin ℚ (Set.range e)).toSubfield at hz
  rw [IntermediateField.adjoin_toSubfield] at hz
  have hle : Subfield.closure (Set.range (algebraMap ℚ K₀) ∪ Set.range e) ≤ Subfield.closure (Set.range e) :=
    Subfield.closure_le.mpr (Set.union_subset (by
      rintro _ ⟨q, rfl⟩
      rw [eq_ratCast (algebraMap ℚ K₀) q]
      exact SubfieldClass.ratCast_mem _ q) Subfield.subset_closure)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp (hle hz)
  have hS : Subring.closure (Set.range e) ≤ (aeval e : MvPolynomial σ ℤ →ₐ[ℤ] K₀).toRingHom.range :=
    Subring.closure_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_range.mpr ⟨X i, aeval_X e i⟩)
  obtain ⟨p, rfl⟩ := RingHom.mem_range.mp (hS ha)
  obtain ⟨q, rfl⟩ := RingHom.mem_range.mp (hS hb)
  exact ⟨p, q, rfl⟩

end CharZeroIntermediateFieldCondition_46

open CharZeroIntermediateFieldCondition_46 in
theorem dualHaveI : DualConditionCondition_15 := by
  intro dual K₀ _ _ γ σ _ _ e he I hI hdom
  haveI := hI
  let f₀ : MvPolynomial σ ℤ →+* K₀ := (aeval e).toRingHom
  let g : MvPolynomial σ ℤ →+* FractionRingMvPolynomialCarrier_2 I := (aeval fun i => valuationIdentity_4 I (Sum.inr i)).toRingHom
  have hg : ∀ p, g p = 0 ↔ f₀ p = 0 := fun p => by
    change aeval (fun i => valuationIdentity_4 I (Sum.inr i)) p = 0 ↔ aeval e p = 0
    rw [show (fun i => valuationIdentity_4 I (Sum.inr i)) = valuationIdentity_4 I ∘ Sum.inr from rfl, ← aeval_rename, aevalIff_57]
    exact hdom p
  haveI : (RingHom.ker f₀).IsPrime := RingHom.ker_isPrime f₀
  letI : Algebra (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := (RingHom.kerLift f₀).toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f₀)
  haveI : IsFractionRing (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨p, q, rfl⟩ := zEqAeval e he z
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by
      rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk, RingHom.kerLift_mk]; rfl⟩
  have hkerImpl : ∀ p ∈ RingHom.ker f₀, g p = 0 := fun p hp => (hg p).mpr (RingHom.mem_ker.mp hp)
  have hφ : Function.Injective (Ideal.Quotient.lift (RingHom.ker f₀) g hkerImpl) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    exact (hg p).mp ((Ideal.Quotient.lift_mk _ _ _).symm.trans ha)
  let ι : K₀ →+* FractionRingMvPolynomialCarrier_2 I := IsFractionRing.lift hφ
  have hι : ∀ i, ι (e i) = valuationIdentity_4 I (Sum.inr i) := fun i => by
    have h1 : algebraMap (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ (Ideal.Quotient.mk _ (X i)) = e i :=
      (RingHom.kerLift_mk f₀ (X i)).trans (aeval_X e i)
    rw [← h1]
    exact (IsFractionRing.lift_algebraMap hφ _).trans ((Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ i))
  haveI : CharZero (FractionRingMvPolynomialCarrier_2 I) := charZero_of_injective_ringHom ι.injective
  have hx : Sum.elim (fun j => valuationIdentity_4 I (Sum.inl j)) (ι ∘ e) = valuationIdentity_4 I := by
    funext i
    rcases i with j | i
    · rfl
    · exact hι i
  let κ : IntermediateField ℚ (FractionRingMvPolynomialCarrier_2 I) := IntermediateField.adjoin ℚ (Set.range fun j => valuationIdentity_4 I (Sum.inl j))
  have hFiniteRangeIdentity_4 : κ.FG := ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hfg : (⊤ : IntermediateField κ (FractionRingMvPolynomialCarrier_2 I)).FG := by
    refine ⟨(Set.finite_range (valuationIdentity_4 I)).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro k _
    exact kMemA I (IntermediateField.adjoin κ (Set.range (valuationIdentity_4 I)))
      (fun i => IntermediateField.subset_adjoin κ (Set.range (valuationIdentity_4 I)) ⟨i, rfl⟩) k
  have hmem : ∀ i, valuationIdentity_4 I i ∈ Algebra.adjoin κ (Set.range fun i : σ => valuationIdentity_4 I (Sum.inr i)) := by
    rintro (j | i)
    · exact Subalgebra.algebraMap_mem _
        (⟨valuationIdentity_4 I (Sum.inl j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ : κ)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i : σ => valuationIdentity_4 I (Sum.inr i)))
      (FractionRingMvPolynomialCarrier_2 I) := by
    refine ⟨fun k => ?_⟩
    obtain ⟨p, q, rfl⟩ := yEqFinsupp I k
    have ha := aevalMemAdjoin _ _ hmem p
    have hb := aevalMemAdjoin _ _ hmem q
    by_cases hq : aeval (valuationIdentity_4 I) q = 0
    · rw [hq, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨_, hb⟩ * Polynomial.X - Polynomial.C ⟨_, ha⟩, fun h0 => hq ?_, ?_⟩
      · have h1 := Polynomial.ext_iff.mp h0 1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
          if_true, one_ne_zero, if_false, sub_zero] at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change aeval (valuationIdentity_4 I) q * (aeval (valuationIdentity_4 I) p / aeval (valuationIdentity_4 I) q) - aeval (valuationIdentity_4 I) p = 0
        rw [mul_comm, div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨t, htsImpl, hbasis⟩ := exists_isTranscendenceBasis_subset (R := κ)
    (Set.range fun i : σ => valuationIdentity_4 I (Sum.inr i))
  haveI : Finite t := ((Set.finite_range _).subset htsImpl).to_subtype
  have hpre : ∀ j : Fin (Nat.card t), ∃ i : σ,
      valuationIdentity_4 I (Sum.inr i) = ((Finite.equivFin t).symm j : FractionRingMvPolynomialCarrier_2 I) :=
    fun j => htsImpl ((Finite.equivFin t).symm j).2
  choose T hT using hpre
  have hIsTranscendenceBasisEqBy : IsTranscendenceBasis κ fun j => valuationIdentity_4 I (Sum.inr (T j)) := by
    have h2 : (fun j => valuationIdentity_4 I (Sum.inr (T j))) = Subtype.val ∘ (Finite.equivFin t).symm := funext hT
    rw [h2]
    exact IsTranscendenceBasis.comp_equiv (Finite.equivFin t).symm hbasis
  obtain ⟨D, isLeftInProof_7, hSpanGtWithLp⟩ := dual (FractionRingMvPolynomialCarrier_2 I) κ (Nat.card t) _ hIsTranscendenceBasisEqBy
  let X : FieldCharZeroCharZeroContractionData :=
    { K := FractionRingMvPolynomialCarrier_2 I
      field := inferInstance
      charZero := inferInstance
      κ := κ
      contractionInProof := hFiniteRangeIdentity_4
      fg := hfg
      s := Nat.card t
      T := fun j => valuationIdentity_4 I (Sum.inr (T j))
      basis := hIsTranscendenceBasisEqBy
      D := D
      vertical := isLeftInProof_7
      dual := hSpanGtWithLp }
  refine ⟨X, fun j => valuationIdentity_4 I (Sum.inl j), ι, T, rfl, ?_, ?_, ?_⟩
  · funext j
    exact (hι (T j)).symm
  · rw [hx, eq_top_iff]
    intro k _
    exact kMemA I (IntermediateField.adjoin ℚ (Set.range (valuationIdentity_4 I)))
      (fun i => IntermediateField.subset_adjoin ℚ (Set.range (valuationIdentity_4 I)) ⟨i, rfl⟩) k
  · intro f
    rw [hx]
    exact @aevalIff_57 _ _ I _ (Ring.toIntAlgebra _) f

end Arithmetic.V.CharZeroCondition
