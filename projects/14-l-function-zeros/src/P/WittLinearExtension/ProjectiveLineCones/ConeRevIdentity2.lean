module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

omit [Fact p.Prime] in
private theorem setIntegralCongrSet {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : IsBoundedWeight p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    IsBoundedWeight p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem linkInProof {f γ : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem measurableNsmulEqMul (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) : IsBoundedWeight p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem filterCone {ω c : ℝ → ℝ≥0} (hω : IsBoundedWeight p ω) (hc : IsBoundedWeight p c) (i : Fin (r + 1)) (m : ℕ) :
    IsWindowRangeWeight p (ZeroFreeHalfPlane.Cone.zMod_16 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c) i) p m) := by
  have hγ : IsBoundedWeight p ((r - (i : ℕ)) • ω + c) := linkInProof (measurableNsmulEqMul _ hω) hc
  have mulLeAdd : ∀ k μ, artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c) i k) := by
    intro k
    have h1 := (measurableNsmulEqMul (r - (i : ℕ)) hω).1
    simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨setIntegralCongrSet ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator ZeroFreeHalfPlane.Cone.measurableSetInProof
  · simp only [ZeroFreeHalfPlane.Cone.zMod_16, ZeroFreeHalfPlane.aevalEqRange]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (mulLeAdd m μ))
  · simp only [ZeroFreeHalfPlane.Cone.zMod_16, ZeroFreeHalfPlane.aevalEqRange]
    exact Set.indicator_of_notMem hμ _

private theorem spanRangeIdentity_40 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, IsWindowRangeWeight p (ZeroFreeHalfPlane.Cone.zMod_16 a p m)) (g : mixedRenamingGroup)
    {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : g • ZeroFreeHalfPlane.spanRange S n a E = ZeroFreeHalfPlane.spanRange S n a (moveVar g E) := by
  rw [ZeroFreeHalfPlane.Cone.spanRangeEqSpan, ZeroFreeHalfPlane.Cone.spanRangeEqSpan, spanIdentity_2]
  exact spanIdentity fun m hm => (S.eqvReflSubmoduleMatrix (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem coneIdentity_78 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, IsWindowRangeWeight p (ZeroFreeHalfPlane.Cone.zMod_16 (A α) p m)) (g : mixedRenamingGroup) {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    g • ZeroFreeHalfPlane.Cone.lNeCard S n A F = ZeroFreeHalfPlane.Cone.lNeCard S n A (moveVar g F) := by
  simp only [ZeroFreeHalfPlane.Cone.lNeCard, spanIdentity_2]
  exact spanIdentity fun α _ => spanRangeIdentity_40 S (hA α) g (((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α)

theorem locEqSubmoduleZMod_3 {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1)} (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : mixedRenamingGroup), moveVar g Z = submoduleZMod_53 ι r ∧
      (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).LocSetoidCondition (moveVar g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := IsUniformLocal.rangeIdentity hZImpl indepInProof_43
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := FamElimInrDepNilData.mvPolynomialEqAlgOfSize (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB hZImpl
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [moveVar, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : mixedRenamingGroup).1.symm ω) l = isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (l : ℕ) : VectorModPow p 0) ω
    have h2 : (g⁻¹ : mixedRenamingGroup).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, isHomogeneousIdentity, finsuppEqCoord]
    rfl
  · have h2 : (FamElimInrDepNilData.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        coordIndex (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).LocSetoidCondition Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := ExportDependsOnTheory.moveLoc_3 h2 g⁻¹
    convert h3 using 1
    simp only [FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul, inv_mul_cancel]
    congr 1
    ext x
    simp [coordIndices, Fin.exists_iff]


theorem coneRevIdentity_5 {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1)} (hZImpl : IsUniformLocal Z) {ω c : ℝ → ℝ≥0}
    (hω : IsBoundedWeight p ω) (hc : IsBoundedWeight p c) (g : mixedRenamingGroup) (w : SpecAlgebraicClosureCarrier) :
    g • coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c)) Z w =
      coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c)) (moveVar g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      IsWindowRangeWeight p (ZeroFreeHalfPlane.Cone.zMod_16 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ω) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 c) i) p m) :=
    filterCone hω hc
  cases w with
  | none =>
    exact coneIdentity_78 S (fun α m => hA (Fin.rev α) m) g hZImpl
  | some v =>
    exact coneIdentity_78 S hA g (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)


end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
