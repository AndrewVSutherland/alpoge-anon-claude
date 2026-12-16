module
public import P.EffectiveVojtaInequality.HeightBounds.System
public import P.EffectiveVojtaInequality.HeightBounds.Derivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.LieSubNormalizerClsData
open MvPolynomial Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Derivation

theorem sumIdentity_122 {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def mvPolynomialInProof_644 (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def idealMvPolynomial_35 : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (mvPolynomialInProof_644 S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def jacobianMatrixOfSections : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((mvPolynomialInProof_644 S) i)

def mvPolynomialInProof_592 (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (jacobianMatrixOfSections S).det else 0)
    (-(Matrix.mulVec (jacobianMatrixOfSections S).adjugate fun i => pderiv (.inl t) ((mvPolynomialInProof_644 S) i)))

def derivationMvPolynomial_7 (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (mvPolynomialInProof_592 S) t l • pderiv l

theorem mvPolynomialIdentity_353 (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (derivationMvPolynomial_7 S) t q = ∑ l, (mvPolynomialInProof_592 S) t l * pderiv l q :=
  sumIdentity_122 _ _ _ _

theorem mvPolynomialIdentity_289 (t : S.σ) (l : S.σ ⊕ S.ν) : (derivationMvPolynomial_7 S) t (X l) = (mvPolynomialInProof_592 S) t l := by
  rw [mvPolynomialIdentity_353]
  simp [pderiv_X, Pi.single_apply]

theorem mvPolynomialEqZero_117 (t : S.σ) (i : S.ν) : (derivationMvPolynomial_7 S) t ((mvPolynomialInProof_644 S) i) = 0 := by
  have h : Matrix.mulVec (jacobianMatrixOfSections S) (Matrix.mulVec (jacobianMatrixOfSections S).adjugate fun i => pderiv (.inl t) ((mvPolynomialInProof_644 S) i)) =
      (jacobianMatrixOfSections S).det • fun i => pderiv (.inl t) ((mvPolynomialInProof_644 S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (jacobianMatrixOfSections S) w = (jacobianMatrixOfSections S).det • (fun i => pderiv (.inl t) ((mvPolynomialInProof_644 S) i)) →
      ∑ x, w x * pderiv (.inr x) ((mvPolynomialInProof_644 S) i) = (jacobianMatrixOfSections S).det * pderiv (.inl t) ((mvPolynomialInProof_644 S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mvPolynomialIdentity_353, Fintype.sum_sum_type]
  simp only [mvPolynomialInProof_592, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem leadDistinct (hl : S.InlLeadCondition_2 lead) (t : S.LeadInlCarrier lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem leadMembership (hl : S.InlLeadCondition_2 lead) (t : S.LeadInlCarrier lead) :
    ∀ a ∈ (idealMvPolynomial_35 S) lead, (derivationMvPolynomial_7 S) t.1 a ∈ (idealMvPolynomial_35 S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [mvPolynomialEqZero_117]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, mvPolynomialIdentity_289]
      simp only [mvPolynomialInProof_592, Sum.elim_inl, if_neg ((leadDistinct S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem aevalEqMatrix {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (jacobianMatrixOfSections S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [jacobianMatrixOfSections, mvPolynomialInProof_644, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem aevalIdentity_171 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((mvPolynomialInProof_644 S) i) = aeval x (S.ρ i) := by
  rw [mvPolynomialInProof_644, aeval_map_algebraMap]

end Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.LieSubNormalizerClsData
