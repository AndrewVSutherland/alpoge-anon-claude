module
public import P.ResidueConePoints.ProfileLinks.SpanUniv
public import P.ResidueConePoints.ProfileLinks.ConeToNNReal
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileLinks.MatrixConditionSpanUniv
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MemFlat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}

private theorem zModIdentity_209 (x : ZMod (p ^ 1)) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold digitAt
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem submoduleZModEqZMod_7 (a : Fin (r + 1) → ZMod (p ^ 1)) (e : MixedSampleSpace → Fin (r + 1) → ZMod p) :
    submoduleZMod_14 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [submoduleZMod_14, natDegreeNeEval, Function.comp_apply, ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.zModEqS le_rfl]
  simp only [zModIdentity_209]

private theorem castGt_3 {e : MixedSampleSpace → Fin (r + 1) → ZMod p} (he : IsUniformLocal e) :
    IsUniformLocal fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have hNeInProof : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (cardEqFintypeCardCardSubtype ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem indicatorEq (f : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (ZeroFreeHalfPlane.aevalEqRange p f) = ZeroFreeHalfPlane.aevalEqRange p f := by
  unfold ZeroFreeHalfPlane.aevalEqRange
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem spanRangeIdentity_15 (S : PrimePowerFiltrationSystem D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
    ZeroFreeHalfPlane.spanRange S n (fun m => ZeroFreeHalfPlane.aevalEqRange p (a m)) E = ZeroFreeHalfPlane.spanRange S n a E := by
  unfold ZeroFreeHalfPlane.spanRange
  congr 1
  funext m
  congr 1
  funext μ
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem spanUnivGtSpanRange (S : PrimePowerFiltrationSystem D) {E : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (0 + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, ZeroFreeHalfPlane.MeasurableCondition 1 (γ α)) :
    ResidueGeometry.IsAsymptotic (spanUniv_4 W (0 + 1) E) (boxSum Finset.univ fun α => ZeroFreeHalfPlane.spanRange S 1 (γ α) (natDegreeNeEval (g α) E))
      (boxSum Finset.univ fun α => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (γ α 0)) (submoduleZMod_14 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  have hl : ∀ α, IsUniformLocal (natDegreeNeEval (g α) E) := by
    intro α
    exact ((iffCardSubmoduleIndep (E := fun α ω => natDegreeNeEval (g α) E ω)).1 (RenamingSupportSingleSubsetTheory.zModGt_6 hE hg)).1 α
  have hx : ∀ α, ResidueGeometry.IsFixedByStabilizer (natDegreeNeEval (g α) E) (ZeroFreeHalfPlane.spanRange S 1 (γ α) (natDegreeNeEval (g α) E)) := fun α =>
    ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.submoduleMatrixSpanRange S (hγ α) (hl α)
  have valuationAlgebraMap_5 : ∀ α, ResidueGeometry.IsAsymptotic (truncEntropySum W (0 + 1) (natDegreeNeEval (g α) E)) (ZeroFreeHalfPlane.spanRange S 1 (γ α) (natDegreeNeEval (g α) E))
      (digitFiltration D (0 + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (γ α i)) (natDegreeNeEval (g α) E)) := fun α =>
    ZeroFreeHalfPlane.Cone.matrixGt_8 S (hγ α) (hl α)
  have key := chartImpl hE g hg (fun α i => ZeroFreeHalfPlane.aevalEqRange p (γ α i)) (fun α i => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.indicatorMeasurableSetIoo (hγ α) i)
    (fun α => ZeroFreeHalfPlane.spanRange S 1 (γ α) (natDegreeNeEval (g α) E)) hx valuationAlgebraMap_5 hp
  simpa only [zero_add, Finset.range_one, spanIdentity_8] using key

private theorem spanUnivGtCast (S : PrimePowerFiltrationSystem D) {e : MixedSampleSpace → Fin (r + 1) → ZMod p} (he : IsUniformLocal e) (a : FinSignTypeAttributeData r)
    (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition 1 (a α)) (w : SpecAlgebraicClosureCarrier) :
    ResidueGeometry.IsAsymptotic (spanUniv_4 W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (coneRev S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (spanUniv_26 D (fun i => a i 0) e w) := by
  have hE := castGt_3 (r := r) he
  cases w with
  | none =>
    have key := spanUnivGtSpanRange S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [coneRev, coneRev_2, ZeroFreeHalfPlane.Cone.lNeCard]
      congr 1
      funext α
      congr 1
      funext ω
      simp [natDegreeNeEval, Matrix.one_apply]
    · simp only [spanUniv_26]
      congr 1
      funext α
      congr 1
      rw [submoduleZModEqZMod_7]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (matrixInProof_53 r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [matrixEqOne_9]; exact isUnit_one)
    have key := spanUnivGtSpanRange S hE _ hg a ha
    convert key using 2
    · simp only [coneRev, coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
      congr 1
    · simp only [spanUniv_26]
      congr 1
      funext α
      congr 1
      rw [submoduleZModEqZMod_7]
      funext ω
      simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53, map_mul, map_pow, map_natCast, map_intCast]

private def coneInProof_39 (p r : ℕ) (ω c : ℝ → ℝ≥0) : FinSignTypeAttributeData r :=
  fun i m => ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_21 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c) i m)

private theorem spanUnivLeCone_2 (S : PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) {e : MixedSampleSpace → Fin (r + 1) → ZMod p}
    (he : IsUniformLocal e) {Δ : Type} {Z' : MixedSampleSpace → Δ} (indepInProof_43 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, IsBoundedWeight p (ω v)) (hc : ∀ v, IsBoundedWeight p (c v))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => spanUniv_26 D (artinLSeries_45 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      coneToNNReal p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        radius (fibZMod p N y s) ^ 2 := by
  set Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with spaceInProof_38
  have hZImpl : IsUniformLocal Z := castGt_3 he
  have cardinalInProof_2 : ∀ ω α, digitAt p 0 (Z ω α) = e ω α := fun ω α => ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.zModEqS le_rfl _
  have hZZ : Indep Z Z' := indepInProof_43.mono (fun ω ω' h => by simp only [spaceInProof_38, h]) (fun _ _ h => h)
  have hIooIdentity : MeasurableSet (ArithmeticProofFramework.PrimePowerModules.windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, MeasurableConditionCondition 1 (coneInProof_39 p r (ω v) (c v)) := by
    intro v i
    obtain ⟨hCone_25, yInProof_6, hPowEqLeTrans_55⟩ := hω v
    obtain ⟨hmcImpl, Bc, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * yInProof_6 + Bc, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ hIooIdentity
      unfold artinLSeries_21 ZeroFreeHalfPlane.Cone.coneInProof_2
      split_ifs
      · exact (hCone_25.const_smul _).add hmcImpl
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold coneInProof_39 ZeroFreeHalfPlane.aevalEqRange
      by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ yInProof_6 := hPowEqLeTrans_55 ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ Bc := hBc ⟨μ, hμ, rfl⟩
        unfold artinLSeries_21 ZeroFreeHalfPlane.Cone.coneInProof_2
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold coneInProof_39 ZeroFreeHalfPlane.aevalEqRange artinLSeries_21 ZeroFreeHalfPlane.Cone.coneInProof_2
      simp
    · unfold coneInProof_39 ZeroFreeHalfPlane.aevalEqRange artinLSeries_21 ZeroFreeHalfPlane.Cone.coneInProof_2
      have : ¬ m < 1 := by omega
      simp [this]
  have finiteIndexInProof_17 : ∀ v, coneRev S 1 (artinLSeries_21 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))) Z (ℓ v) =
      coneRev S 1 (coneInProof_39 p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [coneRev, coneRev_2, ZeroFreeHalfPlane.Cone.lNeCard, Function.comp_apply]
      congr 1
      funext α
      exact (spanRangeIdentity_15 S 1 _ _).symm
    | some u =>
      simp only [coneRev, coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
      congr 1
      funext α
      exact (spanRangeIdentity_15 S 1 _ _).symm
  have hAddBound_23 : ∀ v, spanUniv_26 D (artinLSeries_45 r (ω v) (c v)) e (ℓ v) =
      spanUniv_26 D (fun i => coneInProof_39 p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have mulLeAdd : ∀ i, coneInProof_39 p r (ω v) (c v) i 0 = ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_45 r (ω v) (c v) i) := by
      intro i
      simp [coneInProof_39, artinLSeries_21, artinLSeries_45, ZeroFreeHalfPlane.Cone.coneInProof_2]
    cases ℓ v with
    | none => simp only [spanUniv_26, mulLeAdd, indicatorEq]
    | some u => simp only [spanUniv_26, mulLeAdd, indicatorEq]
  have hVolumeBound : IsUniformLocal fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := hZImpl
  obtain ⟨B, hB, hBZ⟩ := IsUniformLocal.rangeIdentity hVolumeBound hZZ
  obtain ⟨hyInProof_2, ihInProof_2, -, -, hoff, hcongInProof_3⟩ := existsSpanUnivMatrixCondition (W := W) hVolumeBound hB
  have hfd : ∀ x : W.M.F, IsFixedByStabilizer e x → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W 1 fun α ω => Z ω α) hyInProof_2 x := by
    intro x hx
    refine hcongInProof_3 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [cardinalInProof_2] using this
  have hSpanUnivEqBy_3 : ∀ v, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W 1 fun α ω => Z ω α) hyInProof_2 (coneRev S 1 (coneInProof_39 p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((submoduleMatrix_22 S (hT v) hZImpl (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [spaceInProof_38, h]
  have edgeInProof_6 : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W 1 fun α ω => Z ω α) hyInProof_2
      (coneRev S 1 (coneInProof_39 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v hvImpl =>
    ihInProof_2.stepInProof (hSpanUnivEqBy_3 v) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ))
  have valuationAlgebraMap_5 : ∀ v ∈ N, ResidueGeometry.IsAsymptotic (spanUniv_4 W 1 fun α ω => Z ω α)
      (spanUniv_26 D (fun i => coneInProof_39 p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (coneRev S 1 (coneInProof_39 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v hvImpl
    have hfb := matrixConditionSpanUniv (D := D) he (γ := fun i => coneInProof_39 p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (matrixInProof_107 ihInProof_2 (hSpanUnivEqBy_3 v) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ))
      (LevelLift.leAntisymmTransEq_3 (spanUnivGtCast S he _ (hT v) (ℓ v))) (LevelLift.leAntisymmTransEq _ _)).2 ?_
    rw [matrixEqZero_3 hZZ (matrixCondition_10 S (hT v) hZImpl (ℓ v)) (submoduleMatrix_22 S (hT v) hZImpl (ℓ v)) (hy v hvImpl),
      matrixEqZero_3 indepInProof_43 hfb.1 hfb.2 (hy v hvImpl)]
  have h1 := (cardInProof_25 ihInProof_2 N edgeInProof_6 valuationAlgebraMap_5 s).1
  have h2 := coneRevLeCone S hW hZImpl hZZ N ω c hω hc ℓ hℓ hy s
  simp only [← finiteIndexInProof_17] at h1
  simp only [hAddBound_23]
  exact (pow_le_pow_left₀ (valueNonneg _) h1 2).trans h2


theorem spanUnivLeCone (hW : ZeroFreeHalfPlane.IooCondition) (S : PrimePowerFiltrationSystem D) {e : MixedSampleSpace → Fin (r + 1) → ZMod p} (he : IsUniformLocal e)
    {Δ : Type} {Z' : MixedSampleSpace → Δ} (indepInProof_43 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, IsBoundedWeight p (ω v)) (hc : ∀ v, IsBoundedWeight p (c v))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => spanUniv_26 D (artinLSeries_45 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      coneToNNReal p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        radius (fibZMod p N y s) ^ 2 :=
  spanUnivLeCone_2 S hW he indepInProof_43 N ω c hω hc ℓ hℓ hy s

end ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
