module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2
public import P.DiophantineApplications.PowerSeriesAtPoints.CorollariesIntegralCondition

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real AbcStatement Height
open Corollaries.CharZeroTrdegCondition Corollaries.Curves Corollaries.IsSquareCosphericalTheory Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.V.EffectiveForm

def corollariesInProof_228 (B : ℕ) : ℕ := B + 10200

def corollariesInProof_235 (B : ℕ) : ℕ := 136 * (2 * corollariesInProof_228 B ^ 2 + 10)

def corollariesInProof_186 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  corollariesInProof_103 (corollariesInProof_228 B ^ 2) (R (corollariesInProof_228 B ^ 2) (corollariesInProof_235 B))
      (C (corollariesInProof_228 B ^ 2) (corollariesInProof_235 B) + 10) +
    2 * (2 * corollariesInProof_228 B) *
      (B + corollariesInProof_107 (2 * corollariesInProof_228 B) (U (4 * (4 * (2 * corollariesInProof_228 B) + 1) ^ 3))) + 1

def corollariesInProof_175 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + corollariesInProof_186 R C U (B + 2) + 1

def corollariesLogCotangent (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def corollariesInProof_132 (G : ℕ → ℕ) : ℕ :=
  corollariesInProof_175 (fun M t => G (corollariesLogCotangent M t) + M) (fun M t => G (corollariesLogCotangent M t) + 1)
    (fun c => G (c + 2)) (G 7)

def elimInProof_61 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def finrankIdentityDep {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def CharZeroIsAlgClosedCondition_30 : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    CorollariesCondition_5 G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ ValuationAevalCondition (elimInProof_61 e e') (finrankIdentityDep e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (elimInProof_61 e e' j) +
          ∑ l, logHeight₁ (finrankIdentityDep e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def NumberFieldInjectiveCondition_14 : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    InjectiveCondition_2 e → InjectiveCondition_2 e' → (∀ a, x ≠ e a) →
      ValuationAevalCondition (elimInProof_61 e e') (finrankIdentityDep e x) (fun _ _ => 1) E →
        finrank ℚ K * integralIdentityCoeffIdentity e e' x ≤ E

def CorollariesCondition_147 : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → CorollariesCondition_5 G →
    NumberFieldFinrankCondition_165 M 2 t (G (corollariesLogCotangent M t) + M) (G (corollariesLogCotangent M t) + 1)

def CorollariesCondition_485 : Prop := CharZeroIsAlgClosedCondition_30 → NumberFieldInjectiveCondition_14 → CorollariesCondition_147

def CorollariesCondition_636 : Prop :=
  IsOpenImmersionIsIntegralCondition → CharZeroSquarefreeCondition → ∀ G : ℕ → ℕ, NumberFieldGenusCondition G → NatDegreeSquarefreeCondition (G 7)

end Corollaries.RationalDistanceSets
