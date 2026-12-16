module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.RevBijectivePiFinTwoEquivTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem zModIdentity_200 {c c' : VectorModPow p 0} (hc : SubgroupZModFinrankIdentityCondition c) (hc' : SubgroupZModFinrankIdentityCondition c')
    (h : ¬ LinearIndependent (ZMod p) ![reduceModP c, reduceModP c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := iffLinearIndependentUniqueIffVal.1 hc
  have hy := iffLinearIndependentUniqueIffVal.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hNeInProof⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => hNeInProof h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : reduceModP c' = b • reduceModP c := by
    have : t • reduceModP c' = -(s • reduceModP c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hb0Impl : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := bijectiveGtZMod (p := p) (0 + 1)
  obtain ⟨hValuePos_27, filterInProof_54⟩ := hbij.2 fun _ => b
  have hd : digitAt p 0 hValuePos_27 = b := congrFun filterInProof_54 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), digitAt p 0 x = digitAt p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit hValuePos_27 := (isUnitIffZMod (p := p) (n := 0) hValuePos_27).2 (by rw [hd]; exact hb0Impl)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [reduceModP, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, zModIdentity_6, hd]

omit [W.IsDense] in
private theorem indepInProof_25 {c c' : VectorModPow p 0} (h : LinearIndependent (ZMod p) ![reduceModP c, reduceModP c']) :
    Indep (isHomogeneousIdentity ι c) (isHomogeneousIdentity ι c') := by
  have hu := finsuppIdentityEquivFinGt (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := ExportDependsOnTheory.submoduleIndep hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (indepIff.1 hu2).2.2

omit [W.IsDense] in
private theorem measurePrimeIdentity_21 {f : ℝ → ℝ≥0} (hf : IsWindowRangeWeight p f) : weightInner p f (indicatorPrime p) = weightMass p f := by
  unfold weightInner weightMass
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp [indicatorPrime, Set.indicator_of_mem hμ]
  · simp [indicatorPrime, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem matrixEqZero_148 {c c' : VectorModPow p 0} (hc : SubgroupZModFinrankIdentityCondition c) (hc' : SubgroupZModFinrankIdentityCondition c') {f f' : ℝ → ℝ≥0} (hf : IsWindowRangeWeight p f)
    (hf' : IsWindowRangeWeight p f') (hff : weightInner p f f' = 0) :
    conePairing (S.G f 1 1 (isHomogeneousIdentity ι c)) (S.G f' 1 1 (isHomogeneousIdentity ι c')) = 0 := by
  have hE : IsUniformLocal (isHomogeneousIdentity ι c) := lowDependsOn hc
  have hEImpl : IsUniformLocal (isHomogeneousIdentity ι c') := lowDependsOn hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduceModP c, reduceModP c']
  · have hi := indepInProof_25 (ι := ι) hli
    have hx := (S.coneMatrixCondition (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.coneMatrixCondition (n := 1) hEImpl).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact matrixEqZero_3 hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := zModIdentity_200 hc hc' hli
    have e : isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * isHomogeneousIdentity ι c ω := mulEqMvPolynomial ι _ _
    rw [e, S.mulIdentity_30 hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem matrixNonneg_35 {c c' : VectorModPow p 0} (hc : SubgroupZModFinrankIdentityCondition c) (hc' : SubgroupZModFinrankIdentityCondition c') {f : ℝ → ℝ≥0} (hf : IsWindowRangeWeight p f) :
    0 ≤ conePairing (S.G f 1 1 (isHomogeneousIdentity ι c)) (sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι c')) := by
  have hE : IsUniformLocal (isHomogeneousIdentity ι c) := lowDependsOn hc
  have hEImpl : IsUniformLocal (isHomogeneousIdentity ι c') := lowDependsOn hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduceModP c, reduceModP c']
  · have hi := indepInProof_25 (ι := ι) hli
    have hx := (S.coneMatrixCondition (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.coneMatrixCondition (n := 1) hEImpl).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (matrixEqZero_3 hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := zModIdentity_200 hc hc' hli
    have e : isHomogeneousIdentity ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (mulEqMvPolynomial ι (β : ZMod (p ^ (0 + 1))) c) ω
      show linearForm _ ι c ω = _ * linearForm _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.mulIdentity_30 hf le_rfl _ hEImpl]
    have hK := (S.coneMatrixCondition (n := 1) hEImpl).1
    have hGf : S.G f 1 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.rangeEqTop 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have hG1Impl : S.G (indicatorPrime p) 1 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.rangeEqTop 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨indicatorPrime p, 1, filterIndicatorPrime, le_rfl, rfl⟩)
    have hR : sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.rangeEqTop 1 (isHomogeneousIdentity ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ hG1Impl _ hR _ hGf
    rw [S.existsSpanEqMaximalIdealCardEqRingEq hEImpl, matrixIdentity, S.matrixEqMul_2 hf le_rfl hEImpl, S.gram f (indicatorPrime p) 1 1 1 _ hf filterIndicatorPrime le_rfl le_rfl hEImpl,
      measurePrimeIdentity_21 hf] at e2
    norm_num at e2
    linarith

private theorem spanEqWittVector (hok : SubringLamCondition p γ lam) (d : ℕ) :
    (boxSum (Finset.range d) fun l => S.co γ lam 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0))) =
      S.wittVector_4 (lam • indicatorPrime p - γ) ι (low p 0 d) ⊞₂ lam • boxSum (Finset.range d) fun l => sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) := by
  have hγ' : IsWindowRangeWeight p (lam • indicatorPrime p - γ) := (IsWindowRangeWeight.smul filterIndicatorPrime lam).intermediateFieldGt hok.pf.1.1
  have hU : IsUniformLocal fun ω (l : Fin d) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0) ω := by
    have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p 0) d
    have e : (fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p 0) l) ω) =
        fun ω (l : Fin d) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0) ω := by
      funext ω l
      rw [IsDenseAtTopTheory.finrankLeTotalDegree]
    rwa [e] at h
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun (l : Fin d) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0)) hU
  have hZImpl : ∀ l ∈ Finset.range d, S.Z (lam • indicatorPrime p - γ) 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • indicatorPrime p - γ, 1, hγ', le_rfl, (congrFun (S.addIdentityFilterEq_2 (lam • indicatorPrime p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (boxSum (Finset.range d) fun l => S.co γ lam 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0))) =
      boxSum (Finset.range d) fun l =>
        S.Z (lam • indicatorPrime p - γ) 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) ⊞₂ lam • sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) := rfl
  rw [e1, coneInProof_45.spanIdentity_5 hZImpl hR, spanIdentity_3, ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory.wittVectorEqSpan S hγ' d]
  congr 1
  refine spanIdentity fun l _ => ?_
  exact (congrFun (S.addIdentityFilterEq_2 (lam • indicatorPrime p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem submoduleSubfieldMemLow {l d : ℕ} (h : l < d) : (basisVec l : VectorModPow p 0) ∈ ArithmeticProofFramework.PrimePowerModules.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem submoduleSubfield_7 (l : ℕ) : SubgroupZModFinrankIdentityCondition (basisVec l : VectorModPow p 0) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduceModP, digitAt] at h1

private def submoduleSubfield_35 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : VectorModPow p 0 :=
  ∑ l : Fin (r + 1), (matrixInProof_53 r (v : ZMod (p ^ (0 + 1))) α l) • (basisVec (l : ℕ) : VectorModPow p 0)

omit [Fact p.Prime] in
private theorem submoduleSubfield_33 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (submoduleSubfield_35 (p := p) r v α) (α : ℕ) = 1 := by
  unfold submoduleSubfield_35
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixInProof_53]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem submoduleSubfield_34 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : SubgroupZModFinrankIdentityCondition (submoduleSubfield_35 (p := p) r v α) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceModP, Finsupp.mapRange_apply, submoduleSubfield_33, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [digitAt] at h1

omit [Fact p.Prime] in
private theorem submoduleSubfield_29 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    submoduleSubfield_35 (p := p) r v α ∈ ArithmeticProofFramework.PrimePowerModules.low p 0 (r + 1) := by
  unfold submoduleSubfield_35
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (submoduleSubfieldMemLow l.2)

omit [Fact p.Prime] in
private theorem aevalIdentityEqSubmoduleSubfield (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => aevalIdentity_6 (v : ZMod (p ^ 1)) (dNotMemAdjoin ι r ω) α) = isHomogeneousIdentity ι (submoduleSubfield_35 (p := p) r v α) := by
  funext ω
  unfold submoduleSubfield_35 isHomogeneousIdentity
  rw [SupportSingleSubsetIsDenseTheory.fromBlocksIdentity_3]
  simp [natDegreeNeEval, aevalIdentity_6, Matrix.mulVec, dotProduct, IsOpenIsDenseTheory.dNotMemAdjoin]

omit [W.IsDense] in
private theorem spanRangeIdentity_34 {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition 1 b) (E : MixedSampleSpace → ZMod (p ^ 1)) :
    ZeroFreeHalfPlane.spanRange S 1 b E = S.G (ZeroFreeHalfPlane.aevalEqRange p (b 0)) 1 1 E := by
  unfold ZeroFreeHalfPlane.spanRange
  rw [Finset.range_one, spanIdentity_8]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem lowEqSpan_2 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (w : SpecAlgebraicClosureCarrier) :
    ∃ (c : Fin (r + 1) → VectorModPow p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, SubgroupZModFinrankIdentityCondition (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      coneRev S 1 a (dNotMemAdjoin ι r) w = boxSum Finset.univ fun α => S.G (ZeroFreeHalfPlane.aevalEqRange p (a (σ α) 0)) 1 1 (isHomogeneousIdentity ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => basisVec (α : ℕ), Fin.rev, fun α => submoduleSubfield_7 α, fun α => submoduleSubfieldMemLow α.2,
      Fin.rev_bijective, ?_⟩
    show ZeroFreeHalfPlane.Cone.lNeCard S 1 (a ∘ Fin.rev) (dNotMemAdjoin ι r) = _
    unfold ZeroFreeHalfPlane.Cone.lNeCard
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [spanRangeIdentity_34 S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨submoduleSubfield_35 r v, id, submoduleSubfield_34 r v, submoduleSubfield_29 r v, Function.bijective_id, ?_⟩
    show ZeroFreeHalfPlane.Cone.lNeCard S 1 a (fun ω => aevalIdentity_6 (v : ZMod (p ^ 1)) (dNotMemAdjoin ι r ω)) = _
    unfold ZeroFreeHalfPlane.Cone.lNeCard
    congr 1
    funext α
    rw [spanRangeIdentity_34 S (ha α), aevalIdentityEqSubmoduleSubfield v α]
    rfl

private theorem submoduleSubfield_37 (l : ℕ) : SubgroupZModFinrankIdentityCondition (basisVec l : VectorModPow p 0) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduceModP, digitAt] at h1

omit [Fact p.Prime] in
private theorem lowBound_9 {a : VectorModPow p 0} {d : ℕ} (ha : a ∈ ArithmeticProofFramework.PrimePowerModules.low p 0 d) :
    ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap a 1 ≤ ArithmeticProofFramework.PrimePowerModules.low p 0 d := by
  unfold ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem matrixBound_145 {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, conePairing (u i) (v j) ≤ conePairing (boxSum s u) (boxSum t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, conePairing (u i) (v j) ≤ ∑ i ∈ s, conePairing (u i) (boxSum t v) :=
        Finset.sum_le_sum fun i _ => ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (u i) t v
    _ = ∑ i ∈ s, conePairing (boxSum t v) (u i) := Finset.sum_congr rfl fun i _ => matrixIdentity _ _
    _ ≤ conePairing (boxSum t v) (boxSum s u) := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ s u
    _ = conePairing (boxSum s u) (boxSum t v) := matrixIdentity _ _

omit [W.IsDense] in
private theorem measurePrimeEqZero_5 {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    weightInner p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold weightInner
  simp [h]

omit [W.IsDense] in
private theorem measurePrimeEqLam_2 {f : ℝ → ℝ≥0} (hf : IsWindowRangeWeight p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    weightInner p f (lam • indicatorPrime p - gam U) = lam * weightMass p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • indicatorPrime p - gam U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ windowRange p
      · simp [gam, Set.indicator_of_notMem hμ, indicatorPrime, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold weightInner weightMass
  simp_rw [h]
  exact integral_const_mul _ _

private theorem matrixNonneg_50 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : SpecAlgebraicClosureCarrier) :
    0 ≤ conePairing (coneRev S 1 a (dNotMemAdjoin ι r) w) (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) u) := by
  have hUT : MeasurableConditionCondition 1 (coneInProof_6 r 1 (gam U)) := coneGam hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := lowEqSpan_2 S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := lowEqSpan_2 S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (matrixBound_145 _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine matrixEqZero_148 S (hc α) (hc' β) (ZeroFreeHalfPlane.Cone.filterInProof_9 (ha _) 0) (ZeroFreeHalfPlane.Cone.filterInProof_9 (hUT _) 0)
    (measurePrimeEqZero_5 (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [ZeroFreeHalfPlane.aevalEqRange, haU _ 0 μ hμ]
  · simp [ZeroFreeHalfPlane.aevalEqRange, coneEqZero_5 _ 0 μ hμ]

private theorem matrixNonneg_14
    (hok : SubringLamCondition p (gam U) lam) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : SpecAlgebraicClosureCarrier) :
    0 ≤ conePairing (coneRev S 1 a (dNotMemAdjoin ι r) w) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, hclImpl, hσ, hz⟩ := lowEqSpan_2 S (ι := ι) ha w
  have hneg := coneLeMatrix_4 S ha (subgroupZModFinrankIdentity (ι := ι)) w (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1)))
  have hRangeImageIdentity : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).existsCharZeroIsAlgClosed W = negCoordinateFiltration W (coordIndices (p ^ (0 + 1)) ι (r + 1)) := by
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]
  rw [hRangeImageIdentity] at hneg
  set z := coneRev S 1 a (dNotMemAdjoin ι r) w with ratFunc_83
  have hFilterIdentity_8 : IsWindowRangeWeight p (lam • indicatorPrime p - gam U) := IsWindowRangeWeight.intermediateFieldGt (IsWindowRangeWeight.smul (filterIndicatorPrime (p := p)) lam) hok.pf.1.1
  set R := boxSum (Finset.range (r + 1)) fun l => sumMemSubmodule_2 D 1 (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0)) with hSubmoduleConditionEqMaxSubmodule
  have hR : 0 ≤ conePairing z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (matrixBound_145 _ _ _ _)
    exact matrixNonneg_35 S (hc α) (submoduleSubfield_37 l) (ZeroFreeHalfPlane.Cone.filterInProof_9 (ha _) 0)
  set Z' := S.wittVector_4 (lam • indicatorPrime p - gam U) ι (low p 0 (r + 1)) with evalInProof_36
  have hZImpl : (lam : ℝ) * coneInProof_9 p 1 a ≤ conePairing z Z' := by
    rw [hz, matrixIdentity]
    refine le_trans (le_of_eq ?_) (ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ _ _)
    have e : ∀ α, conePairing Z' (S.G (ZeroFreeHalfPlane.aevalEqRange p (a (σ α) 0)) 1 1 (isHomogeneousIdentity ι (c α))) =
        (lam : ℝ) * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a (σ α) 0)) := by
      intro α
      have hf : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (a (σ α) 0)) := ZeroFreeHalfPlane.Cone.filterInProof_9 (ha (σ α)) 0
      rw [matrixIdentity, ← S.wittVectorEqAdd hf (hc α) le_rfl, S.matrixEqBot_2 hf hFilterIdentity_8 (lowBound_9 (hclImpl α)),
        botEqI (hc α) le_rfl, measurePrimeEqLam_2 hf (fun μ hμ => by simp [ZeroFreeHalfPlane.aevalEqRange, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold coneInProof_9 ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a i 0))).symm
  have hsplit := spanEqWittVector S (ι := ι) hok (r + 1)
  unfold PrimePowerFiltrationSystem.spanRange_6
  erw [hsplit]
  have h1 := matrixBound z (Z' ⊞₂ lam • R) (lam • negCoordinateFiltration W (coordIndices (p ^ (0 + 1)) ι (r + 1)))
  have h2 := matrixBound z Z' (lam • R)
  rw [matrixIdentity_2] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ conePairing z (negCoordinateFiltration W (coordIndices (p ^ (0 + 1)) ι (r + 1))) + coneInProof_9 p 1 a)]

theorem matrixNonneg_30 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : SpecAlgebraicClosureCarrier) :
    0 ≤ conePairing (coneRev S 1 a (dNotMemAdjoin ι r) w) (mvPolynomialEqAeval S U lam ι r u) := by
  have hT := matrixNonneg_50 S (ι := ι) hW hUo hUI ha haU w u
  have hV := matrixNonneg_14 S (ι := ι) hok ha haU w
  unfold mvPolynomialEqAeval
  refine le_trans ?_ (matrixBound _ _ _)
  rw [matrixIdentity_2]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.RevBijectivePiFinTwoEquivTheory_2
