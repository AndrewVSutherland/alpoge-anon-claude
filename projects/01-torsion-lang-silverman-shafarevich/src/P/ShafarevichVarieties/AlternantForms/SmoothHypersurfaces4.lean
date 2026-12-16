import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.NonIsotrivialFamilies.EquivFinValuationLeOneIff
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties
open SmoothHypersurfaces (Over)
open SmoothHypersurfaces.MulInvSolveTheory
theorem DetIsEmptySumSigmaTheory.ackMembership (el : SmoothHypersurfacesCondition) (constantCoeffEqAdd : AevalCondition_4) (gi : ValuationSubringAevalCondition_3) (starIdentity_2 : CharZeroIsAlgClosedCondition_22) (sl : ValuationSubringMvPolynomial_3) {s n c₀ d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : LieSubmoduleSubmoduleCondition_2 s n L} (hF : SupportElimInrCondition d F) {O : ValuationSubring L} (o : Over k O) {F' : LieSubmoduleSubmoduleCondition_2 s n K} {g' : GL (Fin n) L}
    (valuationLtOne : MvPolynomialSubtypeCondition c₀ d (O.comap j) F') (e : map j F' = aevalInProof g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, CoeffAlgebraMapCondition k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → MvPolynomialSubtypeCondition c₀ d O' (aevalInProof g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((aevalInProof g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el s n c₀ d
  have h1 : SupportElimInrCondition d (map j F') := e ▸ ((constantCoeffEqAdd s n L F).2.2.2.1 d hF).1 _
  have g1 : MvPolynomialSubtypeCondition c₀ d O (map j F') := by
    obtain ⟨u, l, v⟩ := (ε.good K _ F' ((support_map_of_injective F' j.injective).ge.trans h1)).1 valuationLtOne
    obtain ⟨v0, v1, v2⟩ := mvPolynomialIdentity.1 v
    refine (ε.good L O _ h1).2 ⟨fun α => (congrArg (· ∈ O) (coeff_map j F' α)).mpr (u α), l, ?_⟩
    rw [((constantCoeffEqAdd s n K F').2.2.2.2.2.1 L j).2.2.2.1]
    exact mvPolynomialIdentity.2 ⟨(_root_.map_ne_zero j).2 v0, v1, (congrArg (· ∈ O) (map_inv₀ j _)).mp v2⟩
  obtain ⟨g, I, s1, s2, s3Impl⟩ := starIdentity_2 s n c₀ d k L O _ o g1
  have h2 := ((constantCoeffEqAdd s n L _).2.2.2.1 d h1).1 g.val
  obtain ⟨c2, l, hl⟩ := (ε.good L O _ h2).1 (gi s n c₀ d L O _ g h1 s1 g1)
  have hDLeG : aevalInProof (g' * g).val F = aevalInProof g.val (map j F') := by rw [e, (constantCoeffEqAdd s n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := mvPolynomialIdentity.1 s3Impl
  obtain ⟨b0Impl, b1Impl, b2Impl⟩ := mvPolynomialIdentity.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (aevalInProof g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [hDLeG]; exact s2, by rw [hDLeG]; exact mvPolynomialIdentity.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((ε.good L O _ h1).1 g1).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset b1Impl b2Impl)),
    fun O' _ m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, prodEqMul⟩, maxLeMaxRightMap, modelInProof⟩, sizeInProof, modelInProof_3⟩ := m
  rw [hDLeG]
  obtain ⟨q, z, z1Impl, z2Impl⟩ := logBound_33 (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(ε.good L O' _ h2).2 ⟨prodEqMul, l, mvPolynomialIdentity.2 ⟨b0Impl, modelInProof_3⟩⟩, q, z, z1Impl, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl s n k L O' _ g I ⟨fun a b => ⟨maxLeMaxRightMap (a, b), modelInProof (a, b)⟩, s2, mvPolynomialIdentity.2 ⟨a0, sizeInProof⟩⟩ m1).1 α
  exact (z2Impl c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem smoothHypersurfaces_14 : InrGtFlowData → SmoothHypersurfacesCondition → ValuationSubringAevalCondition_3 → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → SmoothHypersurfaces.ValuationSubringCondition_3 → CharZeroValuationSubringCondition_5 := by
  intro cardFactorial el gi starIdentity_2 sl matrixInProof_62 s n c₀ d k K _ _ _ _ F 𝒯 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ MvPolynomialAlgebraicClosure c₀ d (O.comap (algebraMap K _)) F} =>
    DetIsEmptySumSigmaTheory.ackMembership el cardFactorial.aevalInProof gi starIdentity_2 sl (algebraMap K (AlgebraicClosure K)) (((cardFactorial.aevalInProof s n K F).2.2.2.2.2.1 _ _).2.2.2.2 d hF) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := valuationIdentity_6 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine matrixInProof_62 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end ProjectiveVarieties
