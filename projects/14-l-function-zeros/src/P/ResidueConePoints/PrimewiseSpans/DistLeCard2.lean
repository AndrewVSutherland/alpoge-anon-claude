module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.DistBound
public import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZModFinrankIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem distLeCard_27 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    (hhi : ∀ b j μ, μ ∉ artinLSeries_5 (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : MixedSampleSpace → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) (s : SpecAlgebraicClosureCarrier) :
    dist (fibZMod p N (fun v => boxSum Finset.univ fun b =>
        coneRev S n ((L b).a • artinLSeries_2 r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.idealInclusion p))
      (boxSum Finset.univ fun b => coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (leTransPushNeg p r n) := by
  classical
  have hX : ∀ b, MeasurableConditionCondition n ((L b).a • artinLSeries_2 r (L b).b (L b).c) := fun b => by
    have hb : ZeroFreeHalfPlane.MeasurableCondition n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).measurableConditionPolynomial_2
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).hPolynomialLeN.trans hm')⟩
    have hc : ZeroFreeHalfPlane.MeasurableCondition n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).measurableConditionPolynomial
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).hPolynomialLeN.trans hm')⟩
    exact ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 (L b).a hb hc
  have insertOnePoint : ∀ b, IsUniformLocal (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact ArtinLSeries.FamilyOperations.comapGt (ArtinLSeries.BoxTileEstimates.BoxDepthTheory.kerToFun φ hφ) E hE
  have hEi := ((iffCardSubmoduleIndep (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (fibZMod p N (fun v => (l.map fun b =>
          coneRev S n ((L b).a • artinLSeries_2 r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.idealInclusion p))
        ((l.map fun b => coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (leTransPushNeg p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.valueEqZero_38, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : MixedSampleSpace → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have hEqOneOrNegOneOfMulEqOne : ∀ β ∈ l, ∀ v, IsFixedByStabilizer Z' (coneRev S n ((L β).a • artinLSeries_2 r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have hNeInProof : β ≠ b := fun h => hbl (h ▸ hβ)
        refine IsFixedByStabilizer.mono (submoduleMatrix_22 S (hX β) (insertOnePoint β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', hNeInProof] using this
      have hFilterIdentity_2 : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', IsFixedByStabilizer Z' (g β)) →
          IsFixedByStabilizer Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => valueEqZero_4 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [isometrySmulLipschitzWithEq, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        coneRev S n ((L β).a • artinLSeries_2 r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have hSubmoduleMatrixEqFix : ∀ v ∈ N, IsFixedByStabilizer Z' (y v) := fun v _ => hFilterIdentity_2 l _ fun β hβ => hEqOneOrNegOneOfMulEqOne β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := ZeroFreeHalfPlane.indepGt_8 hEi
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (ZeroFreeHalfPlane.indepGt 0 (hEi.1 x)).symm
            · simp only [hx, if_false]
              exact ZeroFreeHalfPlane.indepGt 0 (hEi.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := distBound_207 S hW hn hp hrp (L b) hN ℓ hℓ hSubmoduleMatrixEqFix (insertOnePoint b) hind (hhi b) s
      have hd1Impl : dist (coneRevIdealInclusion S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibZMod p N y (s.idealInclusion p)) ≤
          Real.sqrt (leTransPushNeg p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have hd2Impl : dist (coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibZMod p N y (s.idealInclusion p))
          (coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => coneRev S n (indicatorMatrixZMod r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (leTransPushNeg p r n) := by
        refine (distBound _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (coneRevIdealInclusion S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (coneRev S n (indicatorMatrixZMod r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => coneRev S n (indicatorMatrixZMod r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (leTransPushNeg p r n)
      calc _ ≤ Real.sqrt (leTransPushNeg p r n) + (l.length : ℝ) * Real.sqrt (leTransPushNeg p r n) :=
            (dist_triangle _ _ _).trans (add_le_add hd1Impl hd2Impl)
        _ = ((b :: l).length : ℝ) * Real.sqrt (leTransPushNeg p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
