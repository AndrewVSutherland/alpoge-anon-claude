import P.FunctionFieldValuations.LaurentExpansions.ExistsLift

noncomputable section
namespace Arithmetic.FunctionFieldValuations.PerfectFieldToSubringInjectiveTheory
open IntermediateField SmoothCurve MilnorWood AlgebraicFunctionFields.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [submoduleInProof_4 k M]

theorem isIntegralIffMonic (h : FunctionFieldValuations.ValuationSubringIdealCondition_2) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : valuationSubringInProof k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, subringEqToSubring]
  exact Iff.rfl

theorem factorialIdentity (h : FunctionFieldValuations.ValuationSubringIdealCondition_2) {t : M} (ht : Transcendental k t) (m : ℕ) :
    submoduleInProof_58 k t m = pImpl (m • (natDegreeBound k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, isIntegralIffMonic h ht, isIntegralIffMonic h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    withZeroIff, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, subtypeIdentity_3 t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem genusIdentity (h : FunctionFieldValuations.ValuationSubringIdealCondition_2) {g : ℕ} (hg : AlgebraMapRangeCondition k M g) : AlgebraicFunctionFields.V.genusImpl k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (natDegreeBound k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, degreeEqFinrank ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (natDegreeBound k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [factorialIdentity h ht] at h1
  rw [hd, canonicalHeights_2] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem pointEqGenus [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : SmoothCurve E) :
    ∃ (C' : SmoothCurve E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.Point → C'.Point), IsPullbackSpecCondition p ∧
      C'.genus = C.genus ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = localRing (e x).valuationLtOne_4 ↔ ∀ f, i f ∈ O ↔ f ∈ localRing x.valuationLtOne_4) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := arithmeticSmoothCurve E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := submoduleSubfield_10.fieldInProof_2 E E' C C' p hp
  obtain ⟨-, u, hu⟩ := submoduleSubfield_10.dimensionInProof_2 E C
  obtain ⟨-, v, hvImpl⟩ := submoduleSubfield_10.dimensionInProof_2 E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).valuationLtOne_4 = x.valuationLtOne_4 := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = localRing y := by rw [← (hvImpl y).1, hy]
    have b : p y = x.valuationLtOne_4 := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).valuationLtOne_4 from (he x).le b]

def isPullbackPasteHoriz [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.Split E m) {C' : SmoothCurve E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.Point → C'.Point) (hp : IsPullbackSpecCondition p)
    (he : ∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4}) : P.Split E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).valuationLtOne_4 = τ.x.valuationLtOne_4 from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((submoduleSubfield_10.branchInProof_7 E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).valuationLtOne_4 = x.valuationLtOne_4 := fun x => (he x).ge rfl
    change (τ.y j).valuationLtOne_4 = (τ.y j').valuationLtOne_4
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.valuationLtOne_4) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem valuationEqIdeal {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurve k) [submoduleInProof_4 k C.field] : ∃ y : C.Point →
    valuationSubringInProof k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = localRing x.valuationLtOne_4 := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := functionFieldGenusAndPoints k C
  have : ∀ x, ∃ P : valuationSubringInProof k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => coeffIdentity_11 _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (valuationIffMaximalIdeal _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end Arithmetic.FunctionFieldValuations.PerfectFieldToSubringInjectiveTheory
