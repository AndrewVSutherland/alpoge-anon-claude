import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Valid
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Tower
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.StarHyperfilter

namespace ComputableAlgebraicNumbers

theorem isSaturatedIffRange (p : ℕ) [Fact p.Prime] (φ : BaseIntNotPairCases) (v : ℕ → PadicAlgCl p) :
    φ.IsSaturatedImpl p v ↔ φ.ValuationConditionConjCondition (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | supportEqAlgebraMap l φ ih => exact ih _

theorem keyPrime : ComputablePredPrimeCondition := by
  classical
  obtain ⟨axImpl, h1, h2⟩ := computableIff
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : BaseIntNotPairCases), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (axImpl (p, n)).ValuationConditionConjCondition P O v) → φ.ValuationConditionConjCondition P O fun _ => 0) ↔ φ.IsSaturatedImpl p fun _ => 0 := by
    intro p _ φ
    rw [isSaturatedIffRange]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (rangeGtAlgebraMap p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := valuationBound_53 ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, b1Impl, b2Impl⟩ := valuationBound_53 (rangeGtAlgebraMap p)
    exact (a2 φ).2 ((iffH1H2 b1Impl a1 φ).1 ((b2Impl φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := affineHeightIdeal.computablePredGtPrime_2 Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : BaseIntNotPairCases),
      φ.encodeBound_2 = x.2 ∧ φ.IsSaturatedImpl x.1 fun _ => 0 :=
    (OptionToListOptionSomeIffTheory.rEPredGt hp.to_re (zeroGt_4 h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (OptionToListOptionSomeIffTheory.rEPredGt_2 hp.not.to_re (OptionToListOptionSomeIffTheory.rEPredGt_2 (affineHeightIdeal.computablePredGt computablePredEqC_3 Computable.snd).not.to_re
    (OptionToListOptionSomeIffTheory.rEPredGt_4 re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := injectiveInProof_28 (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end ComputableAlgebraicNumbers
