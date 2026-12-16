module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueGeometry.FiltrationSystems.WittVector

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.IUnionSingletonEqRangeLsingleApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def finsuppLinearCombination_4 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem finsuppIdentity_103 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    finsuppLinearCombination_4 M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [finsuppLinearCombination_4, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem finsuppIdentity_107 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    finsuppLinearCombination_4 M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [finsuppLinearCombination_4, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem mulIdentity_928 (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    finsuppLinearCombination_4 A ∘ₗ finsuppLinearCombination_4 B = finsuppLinearCombination_4 (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [finsuppIdentity_103, finsuppIdentity_103, map_sum]
    simp only [map_smul, finsuppIdentity_103, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [finsuppIdentity_107 _ (not_lt.1 hl), finsuppIdentity_107 _ (not_lt.1 hl), finsuppIdentity_107 _ (not_lt.1 hl)]

private theorem matrixEqLinearMap_4 : finsuppLinearCombination_4 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [finsuppIdentity_103]
    simp [Matrix.one_apply]
  · exact finsuppIdentity_107 _ (not_lt.1 hl)

end Frame

private def frameInProof_18 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : stableGLModPow p 0 :=
  ⟨LinearEquiv.ofLinearMap (finsuppLinearCombination_4 C) (finsuppLinearCombination_4 C⁻¹)
      (by rw [mulIdentity_928, Matrix.nonsing_inv_mul _ hC, matrixEqLinearMap_4])
      (by rw [mulIdentity_928, Matrix.mul_nonsing_inv _ hC, matrixEqLinearMap_4]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => finsuppIdentity_107 C hn⟩⟩

omit [Fact p.Prime] in
private theorem finrankIdentityEqSubmoduleSubfield_6 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : ResidueGeometry.column (frameInProof_18 C hC) l = ∑ k, C l k • (basisVec (k : ℕ) : VectorModPow p 0) :=
  finsuppIdentity_103 C l

omit [Fact p.Prime] in
private theorem sumIdentity_26 {κ : Type} (s : Finset κ) (f : κ → VectorModPow p 0) (ω : MixedSampleSpace) :
    isHomogeneousIdentity ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, isHomogeneousIdentity ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomogeneousIdentity, linearForm]
  | insert a s ha ih =>
    simp only [isHomogeneousIdentity] at ih ⊢
    simp only [Finset.sum_insert ha, formEqSym, ih]

omit [Fact p.Prime] in
private theorem finrankIdentityIdentity_21 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : MixedSampleSpace) : isHomogeneousIdentity ι (ResidueGeometry.column (frameInProof_18 C hC) l) ω = (C *ᵥ dNotMemAdjoin (p := p) ι r ω) l := by
  rw [finrankIdentityEqSubmoduleSubfield_6, sumIdentity_26]
  simp only [Matrix.mulVec, dotProduct, IsOpenIsDenseTheory.dNotMemAdjoin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [isHomogeneousIdentity, mulEqMvPolynomial]

omit [Fact p.Prime] in
private theorem wittVectorEqLow (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    PrimePowerModules.wittVector_3 (frameInProof_18 C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : VectorModPow p 0, isHomogeneousMemAlgebraMap a 1 = Submodule.span _ {a} := fun a => by simp [isHomogeneousMemAlgebraMap]
  simp only [PrimePowerModules.wittVector_3, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [finrankIdentityEqSubmoduleSubfield_6]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • ResidueGeometry.column (frameInProof_18 C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (mulIdentity_928 C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrixEqLinearMap_4, LinearMap.id_apply] at h
      rw [← h, finsuppIdentity_103, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem coneGt_2 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    ZeroFreeHalfPlane.Cone.lNeCard S 1 (submoduleInProof_86 r 1 (gam U)) (fun ω => C *ᵥ dNotMemAdjoin (p := p) ι r ω) =
      (r : ℝ≥0) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ dNotMemAdjoin (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (frameInProof_18 C hC) l) ω := by
    funext ω l
    exact (finrankIdentityIdentity_21 C hC l ω).symm
  have hU : IsUniformLocal fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (frameInProof_18 C hC) l) ω :=
    matrixZModZModGt (frameInProof_18 C hC) (r + 1)
  have hV : submoduleInProof_86 r 1 (gam U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext i k μ
    simp [submoduleInProof_86, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) := fun _ =>
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, ZeroFreeHalfPlane.Cone.coreIdentityConeEq S hst _ hU, ← wittVectorEqLow C hC, S.wittVectorIdentity_6 hok.pf (fun _ => le_rfl)]
  congr 1
  simp only [ZeroFreeHalfPlane.Cone.lNeCard, PrimePowerFiltrationSystem.fderivEqZero_2]
  refine spanIdentity fun α _ => ?_
  have hc : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 (p := p) hUI 1
  simp [ZeroFreeHalfPlane.spanRange, ZeroFreeHalfPlane.Cone.coneInProof_2, hc]

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.IUnionSingletonEqRangeLsingleApplyTheory
