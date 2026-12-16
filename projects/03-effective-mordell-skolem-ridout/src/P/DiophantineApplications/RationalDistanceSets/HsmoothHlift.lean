module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Polynomial IntermediateField
open Corollaries.Curves Corollaries.IsSquareCosphericalTheory

variable {F : Type} [Field F]

private lemma wEqOne {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma aEqB_54 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (wEqOne hO (sub_ne_zero.2 hab))

private lemma algebraMapEqPowerSeries (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma algebraMapEqPoints [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : PolynomialEvalEvalCondition_2)
    (hlift : CharZeroLaurentSeriesCondition) (hsmoothInProof_3 : LaurentSeriesIsAlgebraicCondition) {G : F[X][X]} {t y : K}
    (hG : IsModel G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (hr2Impl : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (hZcLeLog_2 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ pointsImpl F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, hContDiffAtIdentity_3, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have hValueNeZero_30 : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, hContDiffAtIdentity_3,
      algebraMapEqPowerSeries]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, hZcLeLog_2]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr hr2Impl hValueNeZero_30 hP hq
  obtain ⟨hconst, O, hadmissible_2, hO⟩ := hsmoothInProof_3 F E ψ
  refine ⟨hconst, O, hadmissible_2, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, hContDiffAtIdentity_3])

private lemma subalgebraMetricEqAlgebraMap {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    subalgebraMetric (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [subalgebraMetric, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma degreeLe_13 {b : ℕ} (p : Fin b → F × F) :
    DegreeLe (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma evalEvalLeU {n d U : ℕ} (hsmooth : PolynomialEvalEvalCondition_2) (hlift : CharZeroLaurentSeriesCondition)
    (hsmoothInProof_3 : LaurentSeriesIsAlgebraicCondition) (hspanImpl : NatDegreeAlgebraMapCondition_2) (hsmoothInProof : PerfectFieldFinsuppMembership)
    (hMulLeAdd_2 : CharZeroDegreeLeCondition) (hsmoothInProof_2 : NumberFieldFinrankCondition_196 (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : IsModel G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : DegreeLe G n)
    {p : Fin (4 * n + 1) → F × F} (hp : EvalEvalCondition_2 G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (hr2Impl : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ pointsImpl F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, hZcLeLog_2⟩
    exact algebraMapEqPoints hsmooth hlift hsmoothInProof_3 hG p hr hr2Impl hz hz' hq hZcLeLog_2
  obtain ⟨htrImpl, hspImpl⟩ := hspanImpl F K E G t y _ r n hG hn.1 hr hr2Impl
  have hPolynomialMembership : IsCurveFunctionField F E :=
    ⟨⟨_, htrImpl, Module.finite_def.2 (hspImpl ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have hgeImpl := hsmoothInProof n F K E G t y r p hG hirr h2 hn.1 hp hPolynomialMembership hr hr2Impl
  have hle : functionFieldGenus F E ≤ 4 * (4 * n + 1) ^ 3 :=
    hMulLeAdd_2 (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (degreeLe_13 p) hr
      (by rw [subalgebraMetricEqAlgebraMap]; exact hr2Impl)
  choose! O hadmissible_2 hHt'sIdentity hMonoConditionEqMulAction using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => hadmissible_2 z hz) fun z hz w hw h => ?_).trans
    (hsmoothInProof_2 F hd E hPolynomialMembership hgeImpl hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ hHt'sIdentity w hw
  have hw2Impl : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ hMonoConditionEqMulAction w hw
  exact Prod.ext (aEqB_54 (hadmissible_2 z hz).1 (hHt'sIdentity z hz) hw1)
    (aEqB_54 (hadmissible_2 z hz).1 (hMonoConditionEqMulAction z hz) hw2Impl)

theorem hsmoothHlift : CorollariesCondition_312 := by
  intro hBaseChangeIdentity_3 hsmooth hlift hsmoothInProof_3 hspanImpl hsmoothInProof hMulLeAdd_2 n d U hsmoothInProof_2 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := hBaseChangeIdentity_3 F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact evalEvalLeU hsmooth hlift hsmoothInProof_3 hspanImpl hsmoothInProof hMulLeAdd_2 hsmoothInProof_2 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end Corollaries.RationalDistanceSets
