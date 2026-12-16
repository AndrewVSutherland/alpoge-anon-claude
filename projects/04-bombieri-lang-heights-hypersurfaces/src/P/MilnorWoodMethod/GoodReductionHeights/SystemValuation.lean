import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def CardValuationSubringCondition : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def toNatElim (i : ι) (p : Fin Q.N) : R := if p ∈ Q.metricStrictBound then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def valuationEqOne_2 (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def ackBound (t : ι → Fin Q.N) : R := ∏ i, Q.toNatElim z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.toNatElim z i (t.2 i)
def supportLeLog (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.valuationEqOne_2 S z i (t i)
def algebIdentity (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.valuationEqOne_2 S z i (t.2 i)

end System

def SystemCharZeroCondition : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.ModelCondition → Q.IsPointInProof x →
  Q.formsImpl x = Set.range (fun i => (S i, z i)) → (∃ t, Q.ackBound z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.algebIdentity S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.algebIdentity S z t) ≤ O.valuation (Q.supportLeLog S z t')) ∧
      (∀ a, Q.BelowInProof x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.ackBound z t)) ∧
      (Q.ValuationCondition x O ↔ ∃ t', ∀ t, O.valuation (Q.supportLeLog S z t) ≤ O.valuation (Q.algebIdentity S z t'))

def SystemCharZeroCondition_4 : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.ModelCondition →
  Q.IsPointInProof x → (Q.formsImpl x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.formsImpl x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.IsPointInProof (ρ ∘ x') ∧ Q.formsImpl (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def CharZeroIsAlgebraicCondition_6 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def SystemIsPointCondition : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.IsPointInProof (ρ ∘ x) ↔ Q.IsPointInProof x) ∧ (∀ z ∈ Q.formsImpl x, (z.1, ρ ∘ z.2) ∈ Q.formsImpl (ρ ∘ x)) ∧
  (Q.LowOrbitRangeActionData x → Q.LowOrbitRangeActionData (ρ ∘ x) ∧ (Q.formsImpl (ρ ∘ x)).encard = (Q.formsImpl x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.BelowInProof (ρ ∘ x) O (ρ a) ↔ Q.BelowInProof x (O.comap ρ) a) ∧ (Q.ValuationCondition (ρ ∘ x) O ↔ Q.ValuationCondition x (O.comap ρ)))

def GenusOrderOneCentersIsolated : Prop := GenusImpl.OrderOneCentersIsolated → SystemCharZeroCondition_4
def GenusCondition_10 : Prop := CardValuationSubringCondition → SystemCharZeroCondition → SystemCharZeroCondition_4 → CharZeroIsAlgebraicCondition_6 → SystemIsPointCondition → GenusImpl.SystemCharZeroCondition_2

end Arithmetic.MilnorWood.Cone
