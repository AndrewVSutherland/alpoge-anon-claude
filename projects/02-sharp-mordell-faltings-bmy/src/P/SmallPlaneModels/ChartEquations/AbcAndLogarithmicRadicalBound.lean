module
public import P.SmallPlaneModels.AdmissibleFamilies.UEqZero

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def ValuationCoeffCondition (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def subringInProof_205 : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def abc_and_logarithmicRadicalBound : Subring K := (integralClosure (η.subringInProof_205 l) K).toSubring

theorem abcAndLogarithmicRadicalBoundIffIs {u : K} : u ∈ η.abc_and_logarithmicRadicalBound l ↔ IsIntegral (η.subringInProof_205 l) u := Iff.rfl

private theorem liftsIff {Q : F[X]} :
    ValuationCoeffCondition l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, ValuationCoeffCondition, Valuation.mem_integer_iff]

variable (η l) in
private def valuationInteger_3 : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem subringEqValuationInteger : η.subringInProof_205 l = (valuationInteger_3 η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [valuationInteger_3]⟩
    · rintro _ rfl
      exact ⟨X, by simp [valuationInteger_3]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [valuationInteger_3, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def idealSpan_9 : (l.valuation F).integer[X] →+* η.subringInProof_205 l :=
  (valuationInteger_3 η l).codRestrict _ fun p => subringEqValuationInteger (η := η) ▸ ⟨p, rfl⟩

private theorem surjectiveIdealSpan : Function.Surjective (idealSpan_9 η l) := by
  rintro ⟨u, hu⟩
  rw [subringEqValuationInteger] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem algebraMapEqValuationInteger :
    (algebraMap (η.subringInProof_205 l) K).comp (idealSpan_9 η l) = valuationInteger_3 η l := rfl

omit [NumberField F] in
private theorem aevalAevalEqEval (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem subringIffAeval {u : K} : u ∈ η.subringInProof_205 l ↔ ∃ Q : F[X], ValuationCoeffCondition l Q ∧ aeval η.T Q = u := by
  rw [subringEqValuationInteger]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, liftsIff.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (liftsIff.1 hQ)
    exact ⟨p, rfl⟩

theorem abcAndLogarithmicRadicalBoundIff {u : K} : u ∈ η.abc_and_logarithmicRadicalBound l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, ValuationCoeffCondition l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, logHeightLeFinrank⟩
    have hl : p ∈ lifts (idealSpan_9 η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => surjectiveIdealSpan _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact liftsIff.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [aevalAevalEqEval, eval₂_map, ← logHeightLeFinrank, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (liftsIff.1 (hc n))
    obtain ⟨q, hqPImpl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (idealSpan_9 η l), hq.map _, ?_⟩
    rw [eval₂_map, algebraMapEqValuationInteger, ← h0, aevalAevalEqEval, ← hqPImpl, eval₂_map]
    rfl

private theorem subringLeAbcAndLogarithmicRadical : η.subringInProof_205 l ≤ η.abc_and_logarithmicRadicalBound l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.subringInProof_205 l))

theorem aevalMemAbcAndLogarithmicRadical {Q : F[X]} (hQ : ValuationCoeffCondition l Q) : aeval η.T Q ∈ η.abc_and_logarithmicRadicalBound l :=
  subringLeAbcAndLogarithmicRadical (subringIffAeval.2 ⟨Q, hQ, rfl⟩)

theorem abcAndLogarithmicRadicalBound_2 {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.abc_and_logarithmicRadicalBound l) :
    c • u ∈ η.abc_and_logarithmicRadicalBound l := by
  rw [Algebra.smul_def]
  exact mul_mem (subringLeAbcAndLogarithmicRadical (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem subringLeAdjoin : η.subringInProof_205 l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem aMembership_60 {a : K} (ha : a ∈ η.subringInProof_205 l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem aevalIdentity_222 (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem subringInclusion {u : K} (hu : u ∈ η.abc_and_logarithmicRadicalBound l) : η.RelIndexCondition u := by
  obtain ⟨p, hp, logHeightLeFinrank⟩ := hu
  exact ⟨p.map (Subring.inclusion subringLeAdjoin), hp.map _, by rw [eval₂_map]; exact logHeightLeFinrank⟩

theorem aevalEval {Q : F[X]} (h : aeval η.T Q ∈ η.abc_and_logarithmicRadicalBound l) : ValuationCoeffCondition l Q := by
  have logHeightLeFinrank (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := abcAndLogarithmicRadicalBoundIff.1 h
  have oneLeExpExp : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [logHeightLeFinrank, ← aevalAevalEqEval, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (liftsIff.1 (hc n))
  obtain ⟨q, hqPImpl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← oneLeExpExp, ← hqPImpl, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem aevalEvalIsIntegral {u : K} (hu : u ∈ η.abc_and_logarithmicRadicalBound l) : ValuationCoeffCondition l (η.aevalIdentityTrace u) := by
  refine aevalEval (η := η) ?_
  have h : IsIntegral (η.subringInProof_205 l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    isIntegralTrace _ (fun _ ha => aMembership_60 ha) hu
  rwa [(subringInclusion hu).algebraMapEqAeval_2, aevalIdentity_222] at h

theorem rangeMonomialCoeff {u : K} (hu : u ∈ η.abc_and_logarithmicRadicalBound l) (j : ℕ) :
    ValuationCoeffCondition l ((η.rangeMonomial u).coeff j) := by
  refine aevalEval (η := η) ?_
  have h : IsIntegral (η.subringInProof_205 l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    isIntegralLmul _ (fun _ ha => aMembership_60 ha) hu j
  rwa [← (subringInclusion hu).rangeMonomialAeval, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aevalIdentity_222] at h

end Frame

end Arithmetic.CurveReduction
