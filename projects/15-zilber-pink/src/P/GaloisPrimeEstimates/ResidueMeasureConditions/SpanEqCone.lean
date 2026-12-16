module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd3
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.PrimeDigitModels.DigitModelConstruction.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem submoduleMatrixFoldr_2 {K : Type} [Field K] {W : GaussianGeometry K} {ι Γ : Type} (Z : MixedSampleSpace → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (submoduleMatrixIsClosed (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (submoduleMatrixIsClosed (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem spanEqCone (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, MeasurableCondition n (a i))
    {E : ι → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal (fun o i => E i o)) :
    radius (boxSum s fun i => w.derivationInProof.coneImpl P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.cardEqT P n (a i) (a i) := by
  have hcone : (fun i => w.derivationInProof.coneImpl P n (a i) (E i)) =
      fun i => (w.derivationInProof.core P).evalEqZero_2 (spanRange (w.derivationInProof.sys P h7) n (a i) (E i)) := by
    funext i
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
    rw [dif_pos h7]
  rw [hcone, ← Core.spanIdentity_10 (w.derivationInProof.core P) s fun i => spanRange (w.derivationInProof.sys P h7) n (a i) (E i), ((w.derivationInProof.core P).isometryDistEqEq_2 _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.cardEqT P n (a i) (a i)]
  unfold boxSum
  have hl : ∀ i ∈ s.toList, MeasurableCondition n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, powEqMatrix]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.derivationInProof.sys P h7).coneMatrixCondition (IsUniformLocal.ackMembership hE i)).2 _
      (Cone.coneSpanRange (w.derivationInProof.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      IsUniformLocal.indepGt_4 hE fun t h => hi (h ▸ t.2)
    have hfix := submoduleMatrixFoldr_2 (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => spanRange (w.derivationInProof.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.derivationInProof.sys P h7).coneMatrixCondition (IsUniformLocal.ackMembership hE j)).2 _
          (Cone.coneSpanRange (w.derivationInProof.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [matrixEqZero_3 hind hN.1 hN.2 hfix, ← matrixEqPow,
      Cone.matrixIdentity_47 (w.derivationInProof.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (IsUniformLocal.ackMembership hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory
