module
public import P.EffectiveVojtaInequality.HeightBounds.Tangent

@[expose] public section

noncomputable section
namespace Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition
open MvPolynomial Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.LieSubNormalizerClsData Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Field

variable {S : System} {lead : S.B → S.σ}

theorem leadAlgebraMap (hl : S.InlLeadCondition_2 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((idealMvPolynomial_35 S) lead).minimalPrimes) (hΔ : (jacobianMatrixOfSections S).det ∉ p) :
    (SystemLeadIdealLeadData S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  leadInProof_5 := hl
  minimal := hp
  hJacobianMatrixOfSectionsNotMemP := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  mvPolynomialEqEval y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def modelLead (hl : S.InlLeadCondition_2 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((idealMvPolynomial_35 S) lead).minimalPrimes) (hΔ : (jacobianMatrixOfSections S).det ∉ p) : S.ModelInProof lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (leadAlgebraMap hl p hp hΔ).cardIdentity

theorem modelLeadIdentity (hl : S.InlLeadCondition_2 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((idealMvPolynomial_35 S) lead).minimalPrimes) (hΔ : (jacobianMatrixOfSections S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (modelLead hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((modelLead hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (leadAlgebraMap hl p hp hΔ).subsetAdjoinIdentity x hx

end Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition

namespace Arithmetic.V.valuationInProof
open MvPolynomial Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.LieSubNormalizerClsData Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Field

theorem intersectionComponents : ModelIsAdmissibleCondition := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((idealMvPolynomial_35 S) lead).minimalPrimes ∧ (jacobianMatrixOfSections S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => modelLead hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (idealMvPolynomial_35 S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [idealMvPolynomial_35, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (aevalIdentity_171 S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (jacobianMatrixOfSections S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (aevalEqMatrix S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact modelLeadIdentity hl (e j).1 (e j).2.1 (e j).2.2 x hle

end Arithmetic.V.valuationInProof
