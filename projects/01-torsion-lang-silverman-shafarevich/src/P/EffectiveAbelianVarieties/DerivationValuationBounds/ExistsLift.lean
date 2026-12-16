module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Neron _root_.Arithmetic.AbelianHeights.Dual SmoothPlaces NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace CompAlgebraMapApplyMapDomainCompTheory

theorem algebraMapBound_52 {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (D : Derivation K ℂ ℂ) {β : ℝ≥0} {g : ℕ} (t : Fin g → N)
    (y : N) (a : Fin g → N) (ha : ∀ i, w (algebraMap N ℂ (a i)) ≤ 1)
    (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β)
    (hD : KaehlerDifferential.D K N y = ∑ i, a i • KaehlerDifferential.D K N (t i)) :
    w (D (algebraMap N ℂ y)) ≤ β := by
  have key := congrArg (D.compAlgebraMap N).liftKaehlerDifferential hD
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
    Derivation.compAlgebraMap_apply] at key
  rw [key]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← one_mul β]
  exact mul_le_mul' (ha i) (hβ i)

theorem finiteDimensionalInProof_23 {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem exists_liftImpl {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
    [IsScalarTower E N ℂ] (w : Valuation ℂ ℝ≥0) (x : N) (q : ℂ[X])
    (hq : ∀ i, q.coeff i ∈ Set.range (algebraMap E ℂ) ∧ w (q.coeff i) ≤ 1)
    (h₀ : w (q.eval (algebraMap N ℂ x)) < 1) (h₁ : w (q.derivative.eval (algebraMap N ℂ x)) = 1) :
    ∃ p : E[X], (∀ i, w (algebraMap N ℂ (algebraMap E N (p.coeff i))) ≤ 1) ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).eval x)) < 1 ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).derivative.eval x)) = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : E[X], p.map (algebraMap E ℂ) = q := (lifts_iff_coeff_lifts q).2 fun i => (hq i).1
  have ev : ∀ r : E[X], algebraMap N ℂ ((r.map (algebraMap E N)).eval x) = (r.map (algebraMap E ℂ)).eval
      (algebraMap N ℂ x) := fun r => by
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply]
  refine ⟨p, fun i => ?_, by rwa [ev], by rwa [derivative_map, ev, ← derivative_map]⟩
  have := (hq i).2
  rwa [coeff_map, IsScalarTower.algebraMap_apply E N ℂ] at this

theorem valuationSubringIff {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem redIff_2 {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra AlgebraicClosureCarrier ℂ] {K : GroundImpl} {J : Type} {s : FieldPointAbsoluteValueStrictData} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem mvPolynomialEqAlgebraMap_2 (hG : MvPolynomialAevalCondition_17 s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K AlgebraicClosureCarrier)).support.sup fun d => s.v ((P.map (algebraMap K AlgebraicClosureCarrier)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem mvPolynomialIffAlgebraMap_2 (hG : MvPolynomialAevalCondition_17 s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K AlgebraicClosureCarrier (P.coeff d)) ≤ 1 := by
  rw [mvPolynomialEqAlgebraMap_2 hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K AlgebraicClosureCarrier)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem totalDegreeEqAeval_3 (hG : MvPolynomialAevalCondition_17 s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K AlgebraicClosureCarrier c) := by
  rw [mvPolynomialEqAlgebraMap_2 hG]
  rcases (P.map (algebraMap K AlgebraicClosureCarrier)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K AlgebraicClosureCarrier)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem algebraMapIdentity_465 (hG : MvPolynomialAevalCondition_17 s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K AlgebraicClosureCarrier c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := totalDegreeEqAeval_3 hG r
  obtain ⟨c₂, h₂⟩ := totalDegreeEqAeval_3 hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem mvPolynomialIffAlgebraMap (hG : MvPolynomialAevalCondition_17 s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K AlgebraicClosureCarrier (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, mvPolynomialIffAlgebraMap_2 hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem algebraicIndependent_13 (hT : AlgebraicIndependent AlgebraicClosureCarrier T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K AlgebraicClosureCarrier).injective

theorem ofAlgebraMapEq_2 {K : GroundImpl} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem algebraMapBound_10 (k : DualDualConditionExpansionData) {K : GroundImpl} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (mvPolynomialInProof_1021 : MvPolynomialAevalCondition_9 wK t O)
    (hvalImpl : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation AlgebraicClosureCarrier ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', hO', hchart⟩ := k.valuationSubringInProof_21 K N g wK O t hind hfin mvPolynomialInProof_1021 hvalImpl hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, hO', SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := hchart.span y ((mem y).2 hy)
  exact algebraMapBound_52 w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end CompAlgebraMapApplyMapDomainCompTheory

open CompAlgebraMapApplyMapDomainCompTheory in
theorem derivationCondition_13 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → DerivationCondition_9 := by
  intro k gp _ K _ J _ s w T E M hG hE coreInProof_94 hM D β hβ y toExtInProof_19 hy
  subst hE
  have errInProof_16 := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have isAlgebraicInProof_148 : IsIntegral E' y := (hM y toExtInProof_19).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional isAlgebraicInProof_148
  have := ofAlgebraMapEq_2 N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.dualInProof_11 K (algebraMap K AlgebraicClosureCarrier)).2.1 s
  let algebraMapSubsetAdjoin : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have hadmImpl : ∀ i, algebraMap N ℂ (algebraMapSubsetAdjoin i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hAlgebraMapEqAeval_2 : (fun i => f (algebraMapSubsetAdjoin i)) = T ∘ e.symm := funext hadmImpl
  let F : IntermediateField K N := adjoin K (Set.range algebraMapSubsetAdjoin)
  have subalgebraConditionGt_2 : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨algebraMapSubsetAdjoin (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, hDistLeO⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext hDistLeO
    exact this ▸ hu
  have hfin : FiniteDimensional F N := finiteDimensionalInProof_23 F subalgebraConditionGt_2
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have isLeftIsRight : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => coreInProof_94 z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 toExtInProof_19
    exact fun x => hNM x.2
  have valuationEqOne_53 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (isLeftIsRight x)).2.1
    obtain ⟨c, hc⟩ := algebraMapIdentity_465 hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← errInProof_16.2.1]
    rfl
  have zMod_129 : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (isLeftIsRight x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := exists_liftImpl (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact subalgebraConditionGt_2 _
    · exact (valuationSubringIff v _).2 hp₀
    · exact (redIff_2 v _).2 hp₁
  have hByIdentity_643 : MvPolynomialAevalCondition_9 wK algebraMapSubsetAdjoin O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval algebraMapSubsetAdjoin P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, hAlgebraMapEqAeval_2, mvPolynomialIffAlgebraMap hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K algebraMapSubsetAdjoin := by
    have hMemValuationSubringIff : ⇑f ∘ algebraMapSubsetAdjoin = T ∘ e.symm := hAlgebraMapEqAeval_2
    exact AlgebraicIndependent.of_comp f (hMemValuationSubringIff ▸ algebraicIndependent_13 errInProof_16.1 e)
  have minpolyInProof_4 : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := algebraMapBound_10 k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) algebraMapSubsetAdjoin hind hfin hByIdentity_643 valuationEqOne_53 zMod_129 D
    (fun i => (hadmImpl i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (minpolyInProof_4.symm ▸ hy)
  rwa [minpolyInProof_4] at this

end Arithmetic.AbelianHeights.RelativeForm
