module

public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.ToListEqNilConsNeNilTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem matrixIdentity_1284 {u u' x t : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (hx : L2Filtration.PairingsCancelOnSteps u u' x) (ht : L2Filtration.PairingsCancelOnSteps u u' t) (e : conePairing (S.polynomialIdentity x) (S.polynomialIdentity t) = conePairing x t) :
    conePairing (S.polynomialIdentity x) (S.polynomialIdentity (t ⊞₂ u)) = conePairing x (t ⊞₂ u) := by
  obtain ⟨kt, -, rtImpl⟩ := resEqMatrix S hu hu' ihInProof_2 ht
  obtain ⟨cardBound_4, ixImpl, -⟩ := resEqMatrix S hu hu' ihInProof_2 hx
  rw [rtImpl, (polynomialIdentity_12 S hu hu' ihInProof_2).matrixBound kt cardBound_4, ihInProof_2.matrixBound ht hx, e, ixImpl]

theorem foldrInProof_8 {n n' : h.W.M.F} (ihInProof_2 : L2Filtration.IsOpposite n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, L2Filtration.PairingsCancelOnSteps n n' (u i)) → L2Filtration.PairingsCancelOnSteps n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => ihInProof_2.constInProof_4 0
  | a :: l, hl => ihInProof_2.stepInProof (hl a List.mem_cons_self)
      (foldrInProof_8 ihInProof_2 u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem quantitativeEqMatrix {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, QuantitativeImpl.QuantitativeCondition h (u i) ∧ QuantitativeImpl.QuantitativeCondition h (u' i) ∧ L2Filtration.IsOpposite (u i) (u' i) ∧
      L2Filtration.PairingsCancelOnSteps (u i) (u' i) x ∧ ∀ j ∈ l, L2Filtration.PairingsCancelOnSteps (u i) (u' i) (u j)) →
    conePairing (S.polynomialIdentity x) (S.polynomialIdentity ((l.map u).foldr (· ⊞₂ ·) 0)) = conePairing x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', ihInProof_2, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, boxEqTop]
      exact (resEqMatrix S hu hu' ihInProof_2 hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', ihInProof_2, hx, hj⟩ := hl a List.mem_cons_self
      have ht : L2Filtration.PairingsCancelOnSteps (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        foldrInProof_8 ihInProof_2 u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := quantitativeEqMatrix u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, p3Impl, primrecGtPair, fun j hj' => primrecGt j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, boxMidIdentityEq (u a)]
      exact matrixIdentity_1284 S hu hu' ihInProof_2 hx ht ih

theorem matrixIdentity_695 {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, QuantitativeImpl.QuantitativeCondition h (u i) ∧ QuantitativeImpl.QuantitativeCondition h (u' i) ∧ L2Filtration.IsOpposite (u i) (u' i) ∧ L2Filtration.PairingsCancelOnSteps (u i) (u' i) x ∧
      ∀ j ∈ s, L2Filtration.PairingsCancelOnSteps (u i) (u' i) (u j)) :
    conePairing (S.polynomialIdentity x) (S.polynomialIdentity (boxSum s u)) = conePairing x (boxSum s u) := by
  unfold boxSum
  refine quantitativeEqMatrix S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, p3Impl, primrecGtPair, fun j hj => primrecGt j (Finset.mem_toList.1 hj)⟩

end ArtinLSeries.LamDenseIsDenseLamData.ToListEqNilConsNeNilTheory

end
