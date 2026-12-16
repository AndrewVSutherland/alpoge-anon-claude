module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base
public import P.DiophantineApplications.PowerSeriesAtPoints.IdealQuotient
public import P.DiophantineApplications.PowerSeriesAtPoints.ExistsLift2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Arithmetic.CurveFunctionFields Arithmetic.V

namespace DualConditionErrCondition_4

section Point
variable {k F : Type} [Field k] [Field F] (z : PointImpl k F)

theorem evalIdentity_13 (u : z.A) : z.val u = z.φ u := by
  simp [PointImpl.val]

theorem supportMonomialIdentity_25 (B : z.A[X]) : supportMonomial_8 z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [supportMonomial_8, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact evalIdentity_13 z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem specEqMapRingHom (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact supportMonomialIdentity_25 z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem specLeNatDegree (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem mapRingHomEqT [DecidableEq k] {T : k[X][X]} (hT : IdealIsPrimeCondition_2.biUnionSupport T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  IdealIsPrimeCondition_2.mapRingHomEqT _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (IdealIsPrimeCondition_2.algebraMapMembership_18 h0))⟩, rfl⟩

include hA in
theorem exists_liftImpl [DecidableEq k] {p : k[X]} (hp : IdealIsPrimeCondition_2.biUnionSupport (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := mapRingHomEqT hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem valueNeZero_107 {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem leadingCoeffNeZero_2 [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : IdealIsPrimeCondition_2.biUnionSupport (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply valueNeZero_107 hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := IdealIsPrimeCondition_2.algebraMapMembership_18 (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem leadingCoeffNeZero [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : IdealIsPrimeCondition_2.biUnionSupport T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply valueNeZero_107 hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (IdealIsPrimeCondition_2.algebraMapMembership_18 (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem valueNeZero_627 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem memUnionLeftMemUnionRightMem {k F : Type} [Field k] [Field F] [DecidableEq k] {z : PointImpl k F} {S : Finset k}
    (h : TendstoHeightPushCondition z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem aevalAevalEqEvalEval {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have hdegImpl : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at hdegImpl; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at hdegImpl; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have hb0Impl : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := IdealIsPrimeCondition_3.mulMemLifts _ _ hS a
  obtain ⟨β, hβ, hB⟩ := IdealIsPrimeCondition_3.mulMemLifts _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have hFinrankEqNatDegree_2 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have hNatDegreeEqNatDegreeMulLe : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    hFinrankEqNatDegree_2 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    hNatDegreeEqNatDegreeMulLe ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit hb0Impl hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open IdealIsPrimeCondition_2 in
theorem existsCharZeroPoint {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : PointImpl k F), TendstoHeightPushCondition z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K →
        ¬ IsModel (spec z G) t y := by
  classical
  set S := biUnionSupport A ∪ biUnionSupport B ∪ biUnionSupport (C d) ∪ biUnionSupport G with consInProof_35
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [consInProof_35, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact zNeZero_6 h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨mvPolynomialCastRingHom_6, hinv⟩ := memUnionLeftMemUnionRightMem hz
  have hsA : biUnionSupport A ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsB : biUnionSupport B ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsdImpl : biUnionSupport (C d) ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsG : biUnionSupport G ⊆ S := fun s hs => by simp [consInProof_35, hs]
  obtain ⟨A', hA'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hsA
  obtain ⟨B', hB'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hsB
  obtain ⟨d', hd'⟩ := exists_liftImpl mvPolynomialCastRingHom_6 hsdImpl
  obtain ⟨G', hG'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hsG
  have hInjectiveEqMapInjective : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ hInjectiveEqMapInjective
  have hidImpl : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', specEqMapRingHom] at hM
  have hdA : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective hInjectiveEqMapInjective]
  have hdB : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective hInjectiveEqMapInjective]
  exact IdealIsPrimeCondition_3.notMapRingHom z.φ hidImpl (hdA ▸ hA) (hdB ▸ hB)
    (leadingCoeffNeZero_2 hS hinv hd' hd hsdImpl)
    (leadingCoeffNeZero hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (leadingCoeffNeZero hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open IdealIsPrimeCondition_2 in
theorem existsCharZeroPoint_2 {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : IsModel G t y) (hnc : ¬ IsCurveFunctionField k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : PointImpl k F), TendstoHeightPushCondition z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IsCurveFunctionField F K' →
        ¬ IsModel (spec z G) t' y' := by
  classical
  obtain ⟨x, hIsAlgebraicEqIsIntegral, hxnotImpl⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, instFiniteDimensionalFractionRing hM⟩, hcon⟩
  obtain ⟨μ, hμ0, hAevalNeLeftNeZeroOfMul⟩ := hIsAlgebraicEqIsIntegral
  obtain ⟨P, b, hb0Impl, hPdeg, hPx⟩ := bNeNatDegree hM x
  obtain ⟨E, Q, hE0, hGt_9⟩ := pNeCoeff hM (H := evalDistinct_2 μ P b μ.natDegree)
    (by rw [evalDistinctEqEval_2 μ P b le_rfl hPx, hAevalNeLeftNeZeroOfMul, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply hxnotImpl c
    have hb' := mvPolynomialNeZero hM.transcendental hb0Impl
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := matrixNeZero_54 hb0Impl hPb
  set S := biUnionSupport P ∪ biUnionSupport (C b) ∪ biUnionSupport (C μ) ∪ biUnionSupport (C E) ∪ biUnionSupport Q ∪ biUnionSupport G ∪
    {matrixInProof_156 P b j i b.natDegree} with consInProof_35
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [consInProof_35, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact zNeZero_6 h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' hPolynomialMembership hM' => ?_⟩
  obtain ⟨mvPolynomialCastRingHom_6, hinv⟩ := memUnionLeftMemUnionRightMem hz
  have hsP : biUnionSupport P ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsbImpl : biUnionSupport (C b) ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsμ : biUnionSupport (C μ) ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have insertInProof_7 : biUnionSupport (C E) ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hSMemQ : biUnionSupport Q ⊆ S := fun s hs => by simp [consInProof_35, hs]
  have hsG : biUnionSupport G ⊆ S := fun s hs => by simp [consInProof_35, hs]
  obtain ⟨P', hP'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hsP
  obtain ⟨Q', hQ'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hSMemQ
  obtain ⟨G', hG'⟩ := mapRingHomEqT mvPolynomialCastRingHom_6 hsG
  obtain ⟨b', hb'⟩ := exists_liftImpl mvPolynomialCastRingHom_6 hsbImpl
  obtain ⟨μ', hμ'⟩ := exists_liftImpl mvPolynomialCastRingHom_6 hsμ
  obtain ⟨E', hEImpl⟩ := exists_liftImpl mvPolynomialCastRingHom_6 insertInProof_7
  have hInjectiveEqMapInjective : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ hInjectiveEqMapInjective
  have hidImpl : C E' * evalDistinct_2 μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, evalDistinctEqNatDegree, coe_mapRingHom, hEImpl, hμ', hP', hb', hG', hQ',
      hGt_9]
  rw [← hG', specEqMapRingHom] at hM'
  have hHEIdentity_2 := valueNeZero_627 _ (leadingCoeffNeZero_2 hS hinv hEImpl hE0 insertInProof_7)
  have hHbIdentity := valueNeZero_627 _ (leadingCoeffNeZero_2 hS hinv hb' hb0Impl hsbImpl)
  have hMapRingHom_2 := valueNeZero_627 _ (leadingCoeffNeZero_2 hS hinv hμ' hμ0 hsμ)
  have hIsUnitEqBy_4 := valueNeZero_627 _
    (leadingCoeffNeZero hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have hRenameIdentity : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hIsUnitEqBy_4, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact hInjectiveEqMapInjective)]
  have hEvalDistinctIdentity : C (E'.map z.φ) * evalDistinct_2 (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) hidImpl
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, evalDistinctEqNatDegree, coe_mapRingHom] at this
  have logHeightLeFinrank := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') hEvalDistinctIdentity
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at logHeightLeFinrank
  have hbt := mvPolynomialNeZero hM'.transcendental hHbIdentity
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have hMinpolyIdentity_10 : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [evalDistinctEqEval_2 _ _ _ hMinpolyIdentity_10 hx'] at logHeightLeFinrank
  have oneLeExpExp : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp logHeightLeFinrank with h | h
    · exact absurd h (mvPolynomialNeZero hM'.transcendental hHEIdentity_2)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := hPolynomialMembership.2 x' ⟨μ'.map z.φ, hMapRingHom_2, oneLeExpExp⟩
  have hzeroImpl : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply pEqZero_4 hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective hInjectiveEqMapInjective]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := hRenameIdentity.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((matrixInProof_156 P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((matrixInProof_156 P' b' j i b.natDegree : z.A) : k) = z.A.subtype (matrixInProof_156 P' b' j i b.natDegree) from rfl,
      ← matrixIdentity_655, hP', hb']
    simp [consInProof_35]
  apply valueNeZero_107 hS hinv hmem
  rw [← matrixIdentity_655, sub_eq_zero.mp hzeroImpl, matrixEqZero_74]

end DualConditionErrCondition_4

open DualConditionErrCondition_4 in
theorem inlInr_100 : DualConditionErrCondition_4 := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ IsModel G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := specLeNatDegree z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := IdealIsPrimeCondition_3.existsAlgebraMapFractionRing G hpos hirr
    exact existsCharZeroPoint_2 hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := aevalAevalEqEvalEval G hpos hirr
    exact existsCharZeroPoint hd hA hB hAB

end Corollaries.Curves
