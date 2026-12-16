module

public import P.EffectiveFunctionFields.PrimitiveElementModels.LiftCondition3Cone

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def formsEncodeBound (C : LiftCondition_3.Cone s ρ w θ u T n) : Fin (n + 2) → L := formsImpl C.ℓ ρ θ u (encodeBound T w)

def derivationInProof_2 (C : LiftCondition_3.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (formsEncodeBound C)).toRingHom C.y

end

def ValuationSubringNeZeroUnitGermData : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : LiftCondition_3.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def ValuationConditionArithmetic_2 : Prop := ValuationSubringNeZeroUnitGermData → ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.FamImpl s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : LiftCondition_3.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (rangeEqTop eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (Bounded (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, NatDegreeBoundedDegreeCondition (G^[2000] s) (rangeEqTop k) ∧ NatDegreeBoundedDegreeCondition (G^[2000] s) (eqn k)) ∧
      (∀ i, Bounded (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, derivationInProof_2 C (rangeEqTop (base j)) = aeval (formsEncodeBound C) D * formsEncodeBound C j) ∧
    (∀ q, derivationInProof_2 C (rangeEqTop (product q)) = aeval (formsEncodeBound C) D * ((C.lead : L) * isHomogeneousEqEval_2 ρ θ u (encodeBound X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (formsEncodeBound C)).toRingHom (derivationInProof_2 C (rangeEqTop k) / aeval (formsEncodeBound C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => derivationInProof_2 C (rangeEqTop k) / aeval (formsEncodeBound C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (EffectiveAlgebra.subalgebraInProof_16 fun k => derivationInProof_2 C (rangeEqTop k) / aeval (formsEncodeBound C) D)

def RedData : Prop := ValuationSubringNeZeroUnitGermData → ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.FamImpl s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : LiftCondition_3.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded (G^[2000] s) D ∧ (∀ o, NatDegreeBoundedDegreeCondition (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, derivationInProof_2 C (num o) = aeval (formsEncodeBound C) D * encodeBound X w o

def ValuationConditionArithmetic_4 : Prop := ValuationSubringNeZeroUnitGermData → ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.FamImpl s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : LiftCondition_3.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded g D → (∀ o, NatDegreeBoundedDegreeCondition g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, derivationInProof_2 C (num o) = aeval (formsEncodeBound C) D * encodeBound X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded (G^[2000] g) D' ∧ NatDegreeBoundedDegreeCondition (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      derivationInProof_2 C p * (encodeBound X w none * encodeBound X w (some a) * encodeBound X w (some b)) = aeval (formsEncodeBound C) D'

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic
