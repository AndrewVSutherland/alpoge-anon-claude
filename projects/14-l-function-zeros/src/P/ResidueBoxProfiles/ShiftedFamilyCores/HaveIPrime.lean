module
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.ShiftedFamilyCores.SysCone
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MeasurableConditionIoc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem measurableConstLeRfl {r n : ℕ} : MeasurableConditionCondition n (0 : FinSignTypeAttributeData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem haveIPrime_5 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ, MeasurableConditionCondition n (a φ)) (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal E) (v : SpecAlgebraicClosureCarrier) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    radius ((w.core P).evalEqZero_2 (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E v)) ^ 2 = ∑ φ, coneInProof_3 (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with spaceInProof_38
  have hEcImpl : IsUniformLocal fun o φ => Z φ o := by
    have := ExportDependsOnTheory.submoduleIndep hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨hZu, hAlgebraicIndependentGt⟩ := iffCardSubmoduleIndep.1 hEcImpl
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : FinSignTypeAttributeData r, MeasurableConditionCondition n b ∧ y = coneRev S n b (Z φ) v}
  have h0 : ∀ φ, coneRev S n (0 : FinSignTypeAttributeData r) (Z φ) v = 0 := by
    intro φ
    have h := coneRevEq S (measurableConstLeRfl (r := r) (n := n)) (0 : ℝ≥0) (hZu φ) v
    have h' : ((0 : ℝ≥0) • (0 : FinSignTypeAttributeData r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, SmulBoxSpanDisjointUnionRightData (K φ) := by
    intro φ
    refine ⟨⟨0, measurableConstLeRfl, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => ZeroFreeHalfPlane.LocHeadConsTheory.measurableCondition_10 (hb i) c, (coneRevEq S hb c (hZu φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => ZeroFreeHalfPlane.FrameRangeBoundCondition.measurableConditionGtAdd (hb i) (hb' i), (addIdentity_40 S hb hb' (hZu φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, IsPolarToInvariants y ∧ IsFixedByStabilizer (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨matrixCondition_10 S hb (hZu φ) v, submoduleMatrix_22 S hb (hZu φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hAlgebraicIndependentGt.1)
  have hSubmoduleMatrixIdentity_6 : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (0 : (w.core P).W'.M.F) := fun g _ => valueEqZero_4 g
  obtain ⟨-, hd, -, -⟩ := matrixConditionEqDist (W := (w.core P).W') hAlgebraicIndependentGt hind hK hN
    (x := fun φ => coneRev S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) hSubmoduleMatrixIdentity_6 hSubmoduleMatrixIdentity_6
  have hb0Impl : (boxSum Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold boxSum
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, boxEqTop]
  simp only [boxEqTop, hb0Impl, dist_self] at hd
  have hT : ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E v = boxSum Finset.univ fun φ => coneRev S n (a φ) (Z φ) v := by
    unfold ShiftedCoefficientFamilies.coreInProof_5
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← matrixEqPow, ((w.core P).isometryDistEqEq_2 _ _).1, matrixEqPow, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change radius _ ^ 2 = _
  rw [← matrixEqPow]
  exact matrixIdentity_32 S (ha φ) (ha φ) (hZu φ) v

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory
