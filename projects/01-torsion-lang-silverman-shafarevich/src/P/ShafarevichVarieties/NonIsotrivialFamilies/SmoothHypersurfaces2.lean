import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.NonIsotrivialFamilies.EquivFinValuationLeOneIff
set_option autoImplicit false

open MvPolynomial
namespace SmoothHypersurfaces
open MulInvSolveTheory
theorem MulInvSolveTheory.ackMembership (el : SmoothHypersurfacesCondition) (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (gi : ValuationSubringMvPolynomial_4) (starIdentity_2 : CharZeroIsAlgClosedCondition_22) (sl : ValuationSubringMvPolynomial_3) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (valuationLtOne : MvPolynomialSubtypeCondition (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, CoeffAlgebraMapCondition k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → MvPolynomialSubtypeCondition O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have natDegreeBound : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact mvPolynomialIdentity.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (constantCoeffEqAdd n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : MvPolynomialSubtypeCondition O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := valuationLtOne
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, s3Impl⟩ := starIdentity_2 n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (constantCoeffEqAdd n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := existsCastSubmatrix s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (natDegreeBound O o)).1 ⟨subst g₀.val F₀, by rw [((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (constantCoeffEqAdd n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have hDLeG : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (constantCoeffEqAdd n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := mvPolynomialIdentity.1 s3Impl
  obtain ⟨b0Impl, b1Impl, b2Impl⟩ := mvPolynomialIdentity.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [hDLeG]; exact s2, by rw [hDLeG]; exact mvPolynomialIdentity.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (natDegreeBound O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset b1Impl b2Impl)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, prodEqMul⟩, maxLeMaxRightMap, modelInProof⟩, sizeInProof, modelInProof_3⟩ := m
  rw [hDLeG]
  obtain ⟨q, z, z1Impl, z2Impl⟩ := logBound_33 (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (natDegreeBound O' o')).2 ⟨prodEqMul, l, mvPolynomialIdentity.2 ⟨b0Impl, modelInProof_3⟩⟩, q, z, z1Impl, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨maxLeMaxRightMap (a, b), modelInProof (a, b)⟩, s2, mvPolynomialIdentity.2 ⟨a0, sizeInProof⟩⟩ m1).1 α
  exact (z2Impl c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem smoothHypersurfaces_14 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → ValuationSubringCondition_3 → CharZeroValuationSubringCondition_5 := by
  intro el constantCoeffEqAdd gi starIdentity_2 sl matrixInProof_62 n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ MvPolynomialAlgebraicClosure (O.comap (algebraMap K _)) F} =>
    MulInvSolveTheory.ackMembership el constantCoeffEqAdd gi starIdentity_2 sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := valuationIdentity_6 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine matrixInProof_62 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end SmoothHypersurfaces
