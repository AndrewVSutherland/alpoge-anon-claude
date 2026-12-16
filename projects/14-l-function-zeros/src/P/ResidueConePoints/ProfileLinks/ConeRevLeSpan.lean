module
public import P.ResidueConePoints.ProfileLinks.SpanUniv
public import P.ResidueConePoints.ProfileLinks.MatrixConditionSpanUniv
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.ResidueConePoints.ProfileLinks.SpanRange
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Chart
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.DistEqZeroBot
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanRange
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}

variable (S : PrimePowerFiltrationSystem D)

omit [W.IsDense] in
private theorem spanInProof_14 {Ξ hyInProof_2 : W.M.F} (h : L2Filtration.IsOpposite Ξ hyInProof_2) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.constInProof_4 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.stepInProof (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem leAntisymmInProof_2 (Ξ x : W.M.F) : ResidueGeometry.IsAsymptotic Ξ x x :=
  le_antisymm ((distMeasureLeDist Ξ x x).trans (by simp)) (distMeasureNonneg Ξ x x)

private theorem coordGt {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : MixedSampleSpace → σ → R} (hX : IsUniformLocal X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    IsUniformLocal fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (cardEqFintypeCardCardSubtype f hf)

private theorem zModIdentity_288 {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold digitAt
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem artinLSeries_66 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition m a) (i : ℕ) : IsBoundedWeight p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem measurableConstGe : IsBoundedWeight p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem valueEqZero_816 : ZeroFreeHalfPlane.aevalEqRange p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold ZeroFreeHalfPlane.aevalEqRange; simp

theorem coneRevLeSpan {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → FinSignTypeAttributeData r)
    (hT : ∀ v, MeasurableConditionCondition n (T v)) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      radius (fibZMod p N (fun v => boxSum (Finset.range n) (fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, coneRev S 0 (T v) Z (ℓ v) ⊞₂ y v =
        boxSum (Finset.range 0) (fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : MixedSampleSpace → ZMod (p ^ 0)), ZeroFreeHalfPlane.spanRange S 0 a X = 0 := by
        intro a X
        simp [ZeroFreeHalfPlane.spanRange, boxSum]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 0)),
          ZeroFreeHalfPlane.Cone.lNeCard S 0 a X = 0 := by
        intro a X
        exact LevelLift.spanEqZero_4 fun α _ => hc _ _
      have ht : coneRev S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (boxSum (Finset.range 0) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) (ℓ v)) = 0 :=
        LevelLift.spanEqZero_4 (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg radius (memMapInvFunEq (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
    set E : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have hVolumeBound : IsUniformLocal fun ω α => E α ω := hZImpl
    obtain ⟨B, hB, hBZ⟩ := IsUniformLocal.rangeIdentity hVolumeBound indepInProof_43
    obtain ⟨hyInProof_2, ihInProof_2, -, -, hoff, hcongInProof_3⟩ := existsSpanUnivMatrixCondition (W := W) hVolumeBound hB
    have hud : ∀ j < m + 1, IsUniformLocal (submoduleZMod_78 Z j) := by
      intro j hj
      have h := IsDenseHjTheory.zModGt hVolumeBound
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (cardEqFintypeCardCardSubtype f hf)
    have hMulBound_31 : ∀ v i j, IsBoundedWeight p (T v i j) := fun v i j => artinLSeries_66 (hT v i) j
    have hSubmoduleMatrixEqFix_3 : ∀ v (w : SpecAlgebraicClosureCarrier), ∀ j < m + 1, IsPolarToInvariants (spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) ∧
        IsFixedByStabilizer (submoduleZMod_78 Z j) (spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) :=
      fun v w j hj => matrixConditionSpanUniv (hud j hj) (fun i => hMulBound_31 v i j) w
    have hSpanUniv : ∀ v (w : SpecAlgebraicClosureCarrier), L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (m + 1) E) hyInProof_2
        (boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) := fun v w =>
      spanInProof_14 ihInProof_2 _ _ fun j hj => hcongInProof_3 j (Finset.mem_range.mp hj) _ (hSubmoduleMatrixEqFix_3 v w j (Finset.mem_range.mp hj)).2
    have hlocNoeth : ∀ v (w : SpecAlgebraicClosureCarrier), IsPolarToInvariants (boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) ∧
        IsFixedByStabilizer Z (boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) := by
      intro v w
      obtain ⟨𝒦, spanInProof_19, hmem, hprop⟩ := spanUnivMemMatrixCondition (D := D) hZImpl w
      exact hprop _ (spanInProof_19.spanMembership fun j hj => hmem _ (fun i => hMulBound_31 v i j) j (Finset.mem_range.mp hj))
    have hmainImpl : ∀ v (w : SpecAlgebraicClosureCarrier), ResidueGeometry.IsAsymptotic (spanUniv_4 W (m + 1) E) (coneRev S (m + 1) (T v) Z w)
        (boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := spanUnivMemMatrixCondition (D := D) hZImpl none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have hlinImpl : ∀ α, natDegreeNeEval (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, natDegreeNeEval, Matrix.one_apply, hE]
        have hunif : ∀ α, IsUniformLocal (natDegreeNeEval (g α) E) := by
          intro α
          rw [hlinImpl α]
          exact hZImpl.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, IsUniformLocal fun ω => submoduleZMod_78 Z i ω k := fun i hi k =>
          (hud i hi).comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => ZeroFreeHalfPlane.aevalEqRange p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => ZeroFreeHalfPlane.spanRange S (m + 1) (T v (Fin.rev α)) (natDegreeNeEval (g α) E)
        have key := chartImpl hVolumeBound g isUnit_one γ
          (fun α i => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.indicatorMeasurableSetIoo (hT v (Fin.rev α)) i) x
          (fun α => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.submoduleMatrixSpanRange S (hT v (Fin.rev α)) (hunif α))
          (fun α => ZeroFreeHalfPlane.Cone.matrixGt_8 S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : boxSum Finset.univ x = coneRev S (m + 1) (T v) Z none := by
          simp only [x, hlinImpl]
          rfl
        have hdl : ∀ α i, submoduleZMod_14 i (g α) E = fun ω => submoduleZMod_78 Z i ω α := by
          intro α i
          funext ω
          simp [submoduleZMod_14, natDegreeNeEval, zModIdentity_288, g, Matrix.one_apply, apply_ite, submoduleZMod_78, hE]
        have hb : ∀ α, ∀ i < m + 1, D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using hMulBound_31 v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (measurableConstGe (p := p))) i hi
          have hs : spanUniv_26 D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (submoduleZMod_78 Z i) none =
              D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E) := by
            rw [hdl]
            simp only [spanUniv_26]
            rw [LevelLift.spanIdentity_9 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), valueEqZero_816]
              exact D.aevalIff (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := spanInProof_19.spanIdentity_33 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [spanUniv_26, γ, hdl]
      | some u =>
        obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := spanUnivMemMatrixCondition (D := D) hZImpl (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := matrixInProof_53 r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, matrixEqOne_9]
          exact isUnit_one
        have hlinImpl : ∀ α, natDegreeNeEval (g α) E = fun ω => aevalIdentity_6 (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, natDegreeNeEval, aevalIdentity_6, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, IsUniformLocal (natDegreeNeEval (g α) E) := fun α =>
          coordGt hZImpl g α ((matrixEqOne_33 (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, IsUniformLocal fun ω => aevalIdentity_6 (u : ZMod p) (submoduleZMod_78 Z i ω) k := by
          intro i hi k
          simpa [aevalIdentity_6, Matrix.mulVec, dotProduct] using
            coordGt (hud i hi) (matrixInProof_53 r (u : ZMod p)) k ((matrixEqOne_33 (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => ZeroFreeHalfPlane.aevalEqRange p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => ZeroFreeHalfPlane.spanRange S (m + 1) (T v α) (natDegreeNeEval (g α) E)
        have key := chartImpl hVolumeBound g hgU γ (fun α i => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.indicatorMeasurableSetIoo (hT v α) i) x
          (fun α => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.submoduleMatrixSpanRange S (hT v α) (hunif α))
          (fun α => ZeroFreeHalfPlane.Cone.matrixGt_8 S (hT v α) (hunif α)) hp
        have hx : boxSum Finset.univ x = coneRev S (m + 1) (T v) Z (some u) := by
          simp only [x, hlinImpl]
          rfl
        have hdl : ∀ α i, submoduleZMod_14 i (g α) E = fun ω => aevalIdentity_6 (u : ZMod p) (submoduleZMod_78 Z i ω) α := by
          intro α i
          funext ω
          simp [submoduleZMod_14, natDegreeNeEval, zModIdentity_288, g, matrixInProof_53, aevalIdentity_6, Matrix.mulVec, dotProduct, submoduleZMod_78, hE]
        have hb : ∀ α, ∀ i < m + 1, D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using hMulBound_31 v k i
            · simpa [Pi.single_eq_of_ne hk] using (measurableConstGe (p := p))) i hi
          have hs : spanUniv_26 D (Pi.single α (T v α i)) (submoduleZMod_78 Z i) (some u) =
              D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E) := by
            rw [hdl]
            simp only [spanUniv_26]
            rw [LevelLift.spanIdentity_9 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, valueEqZero_816]
              exact D.aevalIff (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := spanInProof_19.spanIdentity_33 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [spanUniv_26, γ, hdl]
    have valuationAlgebraMap_5 : ∀ v ∈ N, ResidueGeometry.IsAsymptotic (spanUniv_4 W (m + 1) E) (coneRev S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hvImpl
      refine (matrixInProof_107 ihInProof_2 (hSpanUniv v (ℓ v)) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ)) (hmainImpl v (ℓ v))
        (leAntisymmInProof_2 _ _)).2 ?_
      rw [matrixEqZero_3 indepInProof_43 (hlocNoeth v (ℓ v)).1 (hlocNoeth v (ℓ v)).2 (hy v hvImpl),
        matrixEqZero_3 indepInProof_43 (matrixCondition_10 S (hT v) hZImpl (ℓ v)) (submoduleMatrix_22 S (hT v) hZImpl (ℓ v)) (hy v hvImpl)]
    have edgeInProof_6 : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (m + 1) E) hyInProof_2
        ((boxSum (Finset.range (m + 1)) fun j => spanUniv_26 D (fun i => T v i j) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v) :=
      fun v hvImpl => ihInProof_2.stepInProof (hSpanUniv v (ℓ v)) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ))
    exact (cardInProof_25 ihInProof_2 N edgeInProof_6 valuationAlgebraMap_5 s).1

end ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
