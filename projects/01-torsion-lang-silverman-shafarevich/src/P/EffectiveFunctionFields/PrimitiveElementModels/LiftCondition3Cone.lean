module

public import P.ThetaNullHeights.SymmetricForms.LiftCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

open MvPolynomial Arithmetic.V.EffectiveForm Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def encodeBound {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def formsImpl {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * isHomogeneousEqEval_2 ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ NatDegreeBoundedDegreeCondition s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded s Y ∧ Bounded s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (formsImpl ℓ ρ θ u (encodeBound T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ NatDegreeBoundedDegreeCondition s W ∧
    W.eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom ((lead : L) * isHomogeneousEqEval_2 ρ θ u (encodeBound T w) q) = 0
  residueNeEval : (algebraMap K L (aeval w den)) * y = aeval (encodeBound T w) Y ∧
    ∀ o, encodeBound T w o ∈ IntermediateField.adjoin (gen (formsImpl ℓ ρ θ u (encodeBound T w))) {y}

structure ModelInProof {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  rangeEqTop : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ NatDegreeBoundedDegreeCondition s F ∧ Bounded s Δ ∧ (∀ o, NatDegreeBoundedDegreeCondition s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded s off ∧ N ≤ s ∧ (∀ k, NatDegreeBoundedDegreeCondition s (rangeEqTop k) ∧ NatDegreeBoundedDegreeCondition s (eqn k)) ∧
    (∀ i, Bounded s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (formsImpl ℓ ρ θ u (encodeBound T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y = 0 ↔ F ∣ P
  ackBoundEqSum : ∀ o, (num o).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y =
    aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ * encodeBound T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y *
      (encodeBound T w none * encodeBound T w (some (u i)) * encodeBound T w (some (v j))) =
        aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ ^ k
  hBaseIdentity : (∀ j, (rangeEqTop (base j)).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y =
      aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ * formsImpl ℓ ρ θ u (encodeBound T w) j) ∧
    ∀ q, (rangeEqTop (product q)).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y =
      aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ * ((lead : L) * isHomogeneousEqEval_2 ρ θ u (encodeBound T w) q)
  hEqnMembership : ∀ k, (eqn k).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom
    ((rangeEqTop k).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y / aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (rangeEqTop k).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y /
      aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (EffectiveAlgebra.subalgebraInProof_16 fun k => (rangeEqTop k).eval₂ (aeval (formsImpl ℓ ρ θ u (encodeBound T w))).toRingHom y /
      aeval (formsImpl ℓ ρ θ u (encodeBound T w)) Δ)
  gEqInl : ∀ (L' : Type) [Field L'] (x : ι → L'), Specialises w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def ModelInProof.valueImpl (M : ModelInProof s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.rangeEqTop k).eval₂ (aeval (formsImpl M.ℓ ρ θ u (encodeBound T w))).toRingHom M.y /
    aeval (formsImpl M.ℓ ρ θ u (encodeBound T w)) M.Δ

structure SpacePtsConditionCondition (s' : ℕ) (M : ModelInProof s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : Bounded s' res
  ne_zero : res ≠ 0
  evalEqZero_6 : ∀ i, aeval M.valueImpl (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → CardMatrixCondition_2 (n + 2) rel z (· ≠ 0)
end

def ArithmeticAbelianHeightsCondition_55 : Prop := ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.FamImpl s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def ValuationConditionArithmetic : Prop := ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (E : FieldCharZeroCharZeroQuotData) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.FamImpl s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (ModelInProof (G^[99 ^ 2] s) ρ w θ u v X n)

def ValuationConditionCharZeroCondition : Prop := ∀ G, ValuationCondition G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    ModelInProof s ρ w θ u v X n → ∃ M : ModelInProof (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def CardConditionCondition : Prop := CharZeroRelCondition → ∀ G, ValuationCondition G → Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : ModelInProof s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (SpacePtsConditionCondition (G^[99 ^ 2] s) M)

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3
