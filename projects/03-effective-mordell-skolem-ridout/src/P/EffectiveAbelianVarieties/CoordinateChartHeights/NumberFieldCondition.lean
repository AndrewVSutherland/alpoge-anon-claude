import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.AnalyticCones.LinearAlgebraLemmas

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField

def NumberFieldCondition_18 : Prop := ∀ (K : snocLast) [NumberField K] (X : OverSpecGrpGaloisData K),
  (∃ n, ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition X w) ∧ ∃ S : Finset (MatrixSubmoduleArithmeticAction K), ∀ w ∉ S, MvPolynomialSubtypeCondition X w

theorem valuationIff_4 {K : snocLast} {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (n : ℕ) : Dv w n ↔ E.p ∣ n := by
  rw [Dv, E.above, show ((((n : ℤ) : 𝓞 K) : K) : AlgebraicNumbers) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) AlgebraicNumbers) n,
    map_intCast, AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.padicAlgClEqNorm, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem grpProper_2 : NumberFieldCondition_18 := by
  intro K _ X
  obtain ⟨m, hm⟩ := AlgebraicNumberSetting.conclusionInProof_4 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : MatrixSubmoduleArithmeticAction K, ¬ Dv w m.factorial → MvPolynomialSubtypeCondition X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    Pt.ext (hm E.p E.e (not_le.1 fun le => hw ((valuationIff_4 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (valuationIff_4 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((valuationIff_4 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end ExplicitAbelianVarieties
