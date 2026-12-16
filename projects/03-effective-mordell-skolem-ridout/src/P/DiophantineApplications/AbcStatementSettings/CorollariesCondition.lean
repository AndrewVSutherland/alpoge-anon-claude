module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Corollaries.ModelValuationSubringFieldAdjoinData
open NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def EndCondition (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def OverValuationCondition_2 (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def ValuationAevalCondition [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDet_3 x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDet_3 x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then PairForm.normFinrank w else 0) ≤ E
end Defs

def MvPolynomialTotalDegreeCondition_19 (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, EndCondition ρ z p.1 p.2) → OverValuationCondition_2 (N g) T →
        ∃ p ∈ T, ValuationAevalCondition z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def CorollariesCondition_4 (G : ℕ → ℕ) : Prop := MvPolynomialTotalDegreeCondition_19 G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def CorollariesCondition_5 (G : ℕ → ℕ) : Prop := MvPolynomialTotalDegreeCondition_19 G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def CharZeroMvPolynomialCondition_46 : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, Bounded g (H j)) → AevalPderivCondition U H z → Exceptional g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, Bounded (2 ^ g * g) (H' i)) ∧ AevalPderivCondition (U.erase j) H' z

def ExceptionalCardCondition : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ Exceptional e z →
    OverValuationCondition_2 (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ Exceptional e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def MvPolynomialBoundedDegreeCondition_14 : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, Bounded g (ρ i)) → (∀ j, Bounded g (H j)) →
    AevalPderivCondition U H z → (∀ i, EndCondition ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, Bounded g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        TangentImpl R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, matrixDet_3 X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, matrixDet_3 (x i) (v i) (I i)

def CorollariesCondition_400 : Prop := ValuationConditionJumpCondition → CharZeroMvPolynomialCondition_46 → ExceptionalCardCondition → MvPolynomialBoundedDegreeCondition_14 → ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 1 G G' →
  ((MvPolynomialCardCondition_4 G fun g d => G (g + d)) → CorollariesCondition_4 G') ∧ (MvPolynomialCardCondition_7 G G → CorollariesCondition_5 G')

end Corollaries.ModelValuationSubringFieldAdjoinData
