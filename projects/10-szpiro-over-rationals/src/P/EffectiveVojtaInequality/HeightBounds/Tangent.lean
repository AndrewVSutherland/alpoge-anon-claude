module
public import P.EffectiveVojtaInequality.HeightBounds.JacobianMatrixOfSections

@[expose] public section

noncomputable section
namespace Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Field
open MvPolynomial Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Derivation Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.LieSubNormalizerClsData

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure SystemLeadIdealLeadData (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  leadInProof_5 : S.InlLeadCondition_2 lead
  minimal : p ∈ ((idealMvPolynomial_35 S) lead).minimalPrimes
  hJacobianMatrixOfSectionsNotMemP : (jacobianMatrixOfSections S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  mvPolynomialEqEval : ArithmeticValuationCondition_13 f

namespace SystemLeadIdealLeadData
variable (hc : SystemLeadIdealLeadData S lead p f)
include hc

theorem valueEqZero_809 {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (idealMvPolynomial_35 S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem valueEqZero_1355 (i : S.ν) : f ((mvPolynomialInProof_644 S) i) = 0 :=
  hc.valueEqZero_809 (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem inlEqOne_3 (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.valueEqZero_809 (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem jacobianMatrixOfSectionsNeZero : f (jacobianMatrixOfSections S).det ≠ 0 := fun h => hc.hJacobianMatrixOfSectionsNotMemP ((hc.ker _).1 h)

def tangentImpl (t : S.LeadInlCarrier lead) : Derivation ℚ K K :=
  (f (jacobianMatrixOfSections S).det)⁻¹ • derivationInProof_35 ((derivationMvPolynomial_7 S) t.1) hc.mvPolynomialEqEval fun r hr => (hc.ker _).2
    (pMembership_10 _ ((leadMembership S) lead hc.leadInProof_5 t) hc.minimal ((hc.ker r).1 hr))

theorem tangentIdentity_2 (t : S.LeadInlCarrier lead) (s : S.σ) : hc.tangentImpl t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [tangentImpl, Derivation.smul_apply, derivationIdentity_40, mvPolynomialIdentity_289, mvPolynomialInProof_592, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.jacobianMatrixOfSectionsNeZero]
  · simp [h, Ne.symm h]

theorem dEqZero (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have hvImpl : Matrix.mulVec (f.mapMatrix (jacobianMatrixOfSections S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.valueEqZero_1355 i)
    rw [map_zero, aevalIdentity_175 f ((mvPolynomialInProof_644 S) i), mvPolynomialIdentity_9, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jacobianMatrixOfSections, Matrix.of_apply, aevalIdentity_175 f]
  have hdetImpl : (f.mapMatrix (jacobianMatrixOfSections S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.jacobianMatrixOfSectionsNeZero
  have hallImpl : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl) j
  refine eEqZero_6 hc.mvPolynomialEqEval E fun r => ?_
  rw [aevalIdentity_175 f r, mvPolynomialIdentity_9]
  simp [hallImpl]

omit hc in
abbrev cardLead (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.LeadInlCarrier lead)) ≃ S.LeadInlCarrier lead :=
  (Fintype.equivFin _).symm

theorem linearIndependentGtTangent :
    LinearIndependent K fun j => hc.tangentImpl (cardLead S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (cardLead S lead i).1)))) hg
  simp only [sumIdentity_122, tangentIdentity_2, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((cardLead S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem topLeSubmodule_2 : ⊤ ≤ Submodule.span K (Set.range fun j => hc.tangentImpl (cardLead S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (cardLead S lead j).1))) • hc.tangentImpl (cardLead S lead j) := by
    rw [← sub_eq_zero]
    refine hc.dEqZero _ fun s => ?_
    rw [Derivation.sub_apply, sumIdentity_122]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.inlEqOne_3 s
      rw [hs] at h1
      simp [h1]
    · simp only [tangentIdentity_2]
      rw [Finset.sum_eq_single ((cardLead S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def basisCard : Module.Basis (Fin (Fintype.card (S.LeadInlCarrier lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.linearIndependentGtTangent hc.topLeSubmodule_2

theorem basisCardEqTangent (j : Fin (Fintype.card (S.LeadInlCarrier lead))) :
    hc.basisCard j = hc.tangentImpl (cardLead S lead j) :=
  Module.Basis.mk_apply _ _ _

end SystemLeadIdealLeadData

abbrev LeadCarrier_2 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def imLmEqReLm (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (LeadCarrier_2 f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (LeadCarrier_2 f)).symm i).1)

theorem equivFinIdentity_5 (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    imLmEqReLm f ((Finite.equivFin (LeadCarrier_2 f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [imLmEqReLm]

namespace SystemLeadIdealLeadData
variable (hc : SystemLeadIdealLeadData S lead p f)
include hc

theorem intermediateFieldEqTop_9 : IntermediateField.adjoin ℚ (Set.range (imLmEqReLm f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.mvPolynomialEqEval y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (imLmEqReLm f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, equivFinIdentity_5 l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (imLmEqReLm f)) := by
    intro r
    rw [aevalIdentity_175 f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def evalEqZero : AbcStatement.Pair where
  K := K
  M := Nat.card (LeadCarrier_2 f)
  x := imLmEqReLm f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [imLmEqReLm]
    · simpa [imLmEqReLm] using ((Finite.equivFin (LeadCarrier_2 f)).symm i).2
  hIntermediateFieldEqTop := hc.intermediateFieldEqTop_9
  n := Fintype.card (S.LeadInlCarrier lead)
  aevalEqPolynomial := hc.basisCard
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def cardIdentity : S.ModelInProof lead where
  P := hc.evalEqZero
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (aevalIdentity_171 S), ← aevalIdentity_175 f]
    exact hc.valueEqZero_1355 i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (aevalEqMatrix S), ← aevalIdentity_175 f]
    exact hc.jacobianMatrixOfSectionsNeZero
  leadEqSubmatrix := hc.inlEqOne_3
  inlEqValueNonpos_2 := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (LeadCarrier_2 f)).symm i).1, ?_⟩) b
    · exact hc.evalEqZero.x_zero
    · show imLmEqReLm f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (LeadCarrier_2 f) ⟨l, hl⟩).succ, equivFinIdentity_5 l hl⟩
  free := cardLead S lead
  dual := by
    intro j s
    have h := hc.basisCardEqTangent j
    show hc.basisCard j (f (X (.inl s))) = _
    rw [h]
    exact hc.tangentIdentity_2 _ s

theorem subsetAdjoinIdentity {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (aevalIdentity_175 f r).symm
  have hkerImpl : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) hkerImpl).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) hkerImpl (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ hkerImpl).trans (by simp)

end SystemLeadIdealLeadData

end Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Field
