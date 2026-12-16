module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.RangeOneSingleMemSupportedTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem spanRangeIdentity_39 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (k : ℕ) {E : MixedSampleSpace → ZMod (p ^ 1)} (hE : IsUniformLocal E) :
    ZeroFreeHalfPlane.spanRange S 1 (k • ZeroFreeHalfPlane.Cone.coneInProof_2 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold ZeroFreeHalfPlane.spanRange
  rw [Finset.range_one, spanIdentity_8]
  have h1 : (k • ZeroFreeHalfPlane.Cone.coneInProof_2 1 γ) 0 - (k • ZeroFreeHalfPlane.Cone.coneInProof_2 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [ZeroFreeHalfPlane.Cone.coneInProof_2, nsmul_eq_mul]
  have h2 : ZeroFreeHalfPlane.aevalEqRange p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.powIdentity_10 hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem lowBound_11 {a : VectorModPow p 0} {d : ℕ} (ha : a ∈ ArithmeticProofFramework.PrimePowerModules.low p 0 d) :
    ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap a 1 ≤ ArithmeticProofFramework.PrimePowerModules.low p 0 d := by
  unfold ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem submoduleSubfieldMemLow {l d : ℕ} (h : l < d) : (basisVec l : VectorModPow p 0) ∈ ArithmeticProofFramework.PrimePowerModules.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem coneEqSpan_3 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → VectorModPow p 0)
    (hA : ∀ α, SubgroupZModFinrankIdentityCondition (A α)) (E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = isHomogeneousIdentity ι (A α)) :
    ZeroFreeHalfPlane.Cone.lNeCard S 1 (fun α => k α • ZeroFreeHalfPlane.Cone.coneInProof_2 1 γ) E =
      boxSum Finset.univ fun α => (k α : ℝ≥0) • S.wittVector_4 γ ι (ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap (A α) 1) := by
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  congr 1
  funext α
  have hHyx : IsUniformLocal fun ω => E ω α := by
    rw [hE α]
    exact lowDependsOn (hA α)
  rw [spanRangeIdentity_39 S hγ _ hHyx, S.wittVectorEqAdd hγ (hA α) le_rfl, hE α]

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

theorem subringEqSpan (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → subringInProof_5 p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v = boxSum Finset.univ fun i => c i • S.wittVector_4 (gam U) ι (N i) := by
  have hγ : IsWindowRangeWeight p (gam U) := filterGam hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap (basisVec (α : ℕ)) 1,
      fun α => lowBound_11 (submoduleSubfieldMemLow α.2), ?_⟩
    exact coneEqSpan_3 S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => basisVec (α : ℕ))
      (fun α => submoduleSubfield_7 α) (dNotMemAdjoin ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap (submoduleSubfield_35 r v α) 1,
      fun α => lowBound_11 (submoduleSubfield_29 r v α), ?_⟩
    exact coneEqSpan_3 S hγ (fun α => r - (α : ℕ)) (submoduleSubfield_35 r v) (submoduleSubfield_34 r v) _ (aevalIdentityEqSubmoduleSubfield v)

end ArtinLSeries.ProjectiveLineCones.RangeOneSingleMemSupportedTheory
