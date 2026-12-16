import P.ShafarevichVarieties.GeneralTypeCase.Local
import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.G

def ContDiffOnContinuousOnCondition {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def ValuationSubringOverCondition_2 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = Local K x O ∧ ContDiffOnContinuousOnCondition B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, ContDiffOnContinuousOnCondition B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def IsHomogeneousEtaleCoordinates {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    IsFunctionField I x

def CommGroupTopologicalSpaceOpenData {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ Local K x O) ∧ evalInProof D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ Local K x O) → O.valuation (evalInProof D u') ≤ O.valuation (evalInProof D u)

def CharZeroValuationSubringCondition_36 (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), IsHomogeneousEtaleCoordinates (K := K) n x → UniformBounds.subringInProof_4 z D → Over K O → Q N n K R x D O

def IdealSpanCondition_5 : Prop := CharZeroValuationSubringCondition_36 fun _ _ K R _ _ _ x D O => (∃ u, CommGroupTopologicalSpaceOpenData x D O u ∧
  ∀ m g, GT.Regular D m g → g / evalInProof D u ^ m ∈ Local K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, Local K x O ⊆ O' → a ∈ O') → a ∈ Local K x O

def GenerateLocalCondition : Prop := CharZeroValuationSubringCondition_36 fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  Generate K n x' ψ → CommGroupTopologicalSpaceOpenData x D O u → (∀ j, u' j ∈ Local K x' O) → O.valuation (evalInProof D u') ≤ O.valuation (evalInProof D u)

def CharZeroGenerateCondition : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), IsHomogeneousEtaleCoordinates (K := K) n x → IsHomogeneousEtaleCoordinates (K := K) n x' → Generate K n x ψ → Generate K n x' ψ' →
  SameModel K x' ψ' → ∀ O, Over K O → Local K x' O ⊆ Local K x O

def CharZeroValuationSubringCondition_25 : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), UniformBounds.subringInProof_4 z D → UniformBounds.IsTranscendenceBasisValuation K O w 0 → UniformBounds.IooCarrierCondition O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (evalInProof D u) < O.valuation (evalInProof D w)

def SubalgebraIsFractionRingCondition_9 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), ContDiffOnContinuousOnCondition B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, ContDiffOnContinuousOnCondition B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def CharZeroGenerateCondition_2 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), IsHomogeneousEtaleCoordinates (K := K) 2 x → IsHomogeneousEtaleCoordinates (K := K) 2 x' → Generate K 2 x' ψ' →
    ∀ O, Over K O → Local K x' O ⊆ Local K x O

def CharZeroIdealCondition : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  IsCanonicallyPolarised n d I → IsGeneral n d I

def IdealBirationalCondition : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (AddSubmonoidSubmoduleCarrier N K))) (T : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, Birational K I J) → ∃ T' : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), IsFunctionField I x ∧ IsFunctionField J x'

structure EffectiveChartAtData : Prop extends D.IdealIdentitySummandData where
  aevalIdentityWittVector : DerivationIsHomogeneousCondition
  effectiveInProof_8 : GenValuationSubringCondition

structure ArithmeticPointsLogHeightData : Prop where
  hMap_105 : EffectiveChartAtData → ValuationSubringOverCondition_2
  chartAt : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5
  hMap_137 : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition
  hMap_126 : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition → CharZeroGenerateCondition
  expansionInProof_2 : EffectiveChartAtData → CharZeroValuationSubringCondition_25
  hMap_128 : EffectiveChartAtData → SubalgebraIsFractionRingCondition_9
  hMap_148 : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition → CharZeroValuationSubringCondition_25 → SubalgebraIsFractionRingCondition_9 → CharZeroGenerateCondition_2
  hMap_127 : EffectiveChartAtData → ValuationSubringOverCondition_2 → CharZeroIdealCondition
  pick : EffectiveChartAtData → IdealBirationalCondition
  inst : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GeneralTypeCase.CharZeroIdealCondition_2

theorem idealIsGeneral (a : CharZeroGenerateCondition) (s : CharZeroGenerateCondition_2) (g : CharZeroIdealCondition) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), IsRigid n d I → IsGeneral n d I) ∧ ∀ (I J : Ideal (AddSubmonoidSubmoduleCarrier N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), IsRigid n d I → IsRigid n d J → IsFunctionField I x → IsFunctionField J x' → SameModel K x x' := by
  have gen : ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), IsRigid n d I → IsGeneral n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsRigid n d I → IsFunctionField I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (AddSubmonoidSubmoduleCarrier N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), IsRigid n d I → IsRigid n d J →
      IsFunctionField I x → IsFunctionField J x' → ∀ O, Over K O → Local K x' O ⊆ Local K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : IsHomogeneousEtaleCoordinates (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : IsHomogeneousEtaleCoordinates (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem hyperbolicGtAck (o : EffectiveChartAtData) (q : ArithmeticPointsLogHeightData) : (FieldCase.CharZeroIntermediateFieldCondition → CountImpl) ∧ (SummandCompactnessTheory.CharZeroIntermediateFieldCondition → MvPolynomialTermMonomialIhaCases) := by
  have hChartAt_4 := q.hMap_105 o
  have hChartAtIdentity := q.chartAt o hChartAt_4
  have hChartAt_5 := q.hMap_137 o hChartAt_4 hChartAtIdentity
  have hChartAt_6 := q.hMap_126 o hChartAt_4 hChartAtIdentity hChartAt_5
  have hExpansionIdentity := q.expansionInProof_2 o
  have hChartAt_3 := q.hMap_128 o
  have hChartAt := q.hMap_148 o hChartAt_4 hChartAtIdentity hChartAt_5 hExpansionIdentity hChartAt_3
  have hChartAt_2 := q.hMap_127 o hChartAt_4
  have interInProof_4 := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := idealIsGeneral hChartAt_6 hChartAt hChartAt_2 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := interInProof_4 N K {I | IsRigid n d I ∧ GoodOutside n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := interInProof_4 N K {I | IsRigid n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      SmoothCase.IsSmoothMoveCondition n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end ProjectiveVarieties.G
