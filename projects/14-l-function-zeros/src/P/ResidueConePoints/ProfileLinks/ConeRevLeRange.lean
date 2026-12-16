module
public import P.ResidueConePoints.ProfileLinks.ConeToNNReal
public import P.ResidueConePoints.ProfileLinks.ConeRevLeSpan
public import P.ResidueConePoints.ProfileLinks.MatrixConditionSpanUniv
public import P.ResidueConePoints.ProfileLinks.SpanUnivLeCone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms RevMeasureTheoryTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem submoduleMatrix_147 {Γ : Type} (Y : MixedSampleSpace → Γ) : IsFixedByStabilizer Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [RadialMetricAction.valueEqZero_3]

omit [W.IsDense] in
private theorem submoduleMatrixSpan_10 {Γ : Type} {Y : MixedSampleSpace → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, IsFixedByStabilizer Y (u i)) : IsFixedByStabilizer Y (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, IsFixedByStabilizer Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact submoduleMatrix_147 Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ShareDistSmulTheory.submoduleMatrixGt (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem hmHB {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    MeasurableConditionCondition n (artinLSeries_21 r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [artinLSeries_21, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [artinLSeries_21, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [artinLSeries_21, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem artinLSeries_65 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (j : ℕ) : IsBoundedWeight p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem hmHB_2 {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) (j : ℕ)
    (i : Fin (r + 1)) : IsBoundedWeight p (artinLSeries_45 r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [artinLSeries_45, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem zModGt_96 {j k : ℕ} (hjk : j < k) (hknImpl : k ≤ n) :
    IsDeterminedBy (submoduleZMod_78 Z j) (zModQ k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [submoduleZMod_78]
  rw [← zModIdentity_7 hjk hknImpl (Z ω α), ← zModIdentity_7 hjk hknImpl (Z ω' α)]
  exact congrArg (digitAt p j) h1

private theorem zModToFun_3 (hZImpl : IsUniformLocal Z) {k : ℕ} (hk : k < n) : IsUniformLocal (submoduleZMod_78 Z k) := by
  have hG := ResidueGeometry.zModGt (E := fun α ω => Z ω α) hZImpl
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (cardEqFintypeCardCardSubtype f hf)

private theorem indepGt_31 (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ} (indepInProof_43 : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (submoduleZMod_78 Z k) (pairVariables Z' (zModQ k fun α ω => Z ω α)) := by
  have logDiscr_22 := indepSubmoduleZMod (E := fun α ω => Z ω α) hZImpl (i := k) hk.le
  have hf1 : IsDeterminedBy (submoduleZMod_78 Z k) (submoduleZMod_39 k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (submoduleZMod_78 Z k) (zModQ k fun α ω => Z ω α) :=
    logDiscr_22.symm.mono hf1 (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hpreimageSub : IsDeterminedBy (pairVariables (submoduleZMod_78 Z k) (zModQ k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (digitAt p k) (congrFun h α))
      (funext fun α => congrArg (lowDigits p k) (congrFun h α))
  have hi2Impl : Indep Z' (pairVariables (submoduleZMod_78 Z k) (zModQ k fun α ω => Z ω α)) :=
    indepInProof_43.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hpreimageSub
  exact (Indep.elimInProof hi2Impl hi1).2

include S in
private theorem submoduleMatrixLeRange (hW : ZeroFreeHalfPlane.IooCondition) (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, ZeroFreeHalfPlane.MeasurableCondition n (ω v)) (hc : ∀ v, ZeroFreeHalfPlane.MeasurableCondition n (c v))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, IsFixedByStabilizer Z' (y v)) →
      radius (fibZMod p N (fun v => boxSum (Finset.range k) (fun j =>
              spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, coneToNNReal p r N ω c j + radius (fibZMod p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [boxSum, xIdentity]
  | succ k ih =>
    intro hk y hy
    have hknImpl : k < n := hk
    have hsplit : ∀ v ∈ N,
        boxSum (Finset.range (k + 1)) (fun j => spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v =
          spanUniv_26 D (artinLSeries_45 r (ω v k) (c v k)) (submoduleZMod_78 Z k) (ℓ v) ⊞₂
            (boxSum (Finset.range k) (fun j => spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hvImpl
      obtain ⟨𝒦, spanInProof_19, hmem, hprop⟩ := spanUnivMemMatrixCondition (D := D) hZImpl (ℓ v)
      have hP : ∀ j < n, spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (hmHB_2 (hω v) (hc v) j) j hj
      have hB : boxSum (Finset.range k) (fun j => spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v)) ∈ 𝒦 :=
        spanInProof_19.spanMembership fun j hj => hP j (by simp at hj; omega)
      rw [IndepIsDenseTheory.spanIdentity_22 spanInProof_19 (fun j hj => hP j (by omega)), boxMidIdentityEq (boxSum _ _)]
      have h := (distIdentity_2 indepInProof_43 (hprop _ (hP k hknImpl)).1 (hprop _ hB).1
        (hprop _ (spanInProof_19.box _ (hP k hknImpl) _ hB)).1 (hprop _ (hP k hknImpl)).2 (hprop _ hB).2
        (submoduleMatrix_147 Z') (hy v hvImpl)).2.2
      rw [boxEqTop, xIdentity] at h
      exact h.symm
    have hSubmoduleMatrix_2 : ∀ v ∈ N, IsFixedByStabilizer (pairVariables Z' (zModQ k fun α ω => Z ω α))
        (boxSum (Finset.range k) (fun j => spanUniv_26 D (artinLSeries_45 r (ω v j) (c v j)) (submoduleZMod_78 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hvImpl
      refine ShareDistSmulTheory.submoduleMatrixGt (submoduleMatrixSpan_10 _ _ fun j hj => ?_)
        ((hy v hvImpl).mono (ExportDependsOnTheory.submoduleInjective _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((matrixConditionSpanUniv (D := D) (zModToFun_3 hZImpl (by omega)) (hmHB_2 (hω v) (hc v) j)
        (ℓ v)).2.mono (zModGt_96 hj' hknImpl.le))).mono (ExportDependsOnTheory.submoduleInjective_2 _ _)
    have hValueEqZero_19 := spanUnivLeCone (D := D) hW S (zModToFun_3 hZImpl hknImpl) (indepGt_31 hZImpl indepInProof_43 hknImpl) N
      (fun v => ω v k) (fun v => c v k) (fun v => artinLSeries_65 (hω v) k) (fun v => artinLSeries_65 (hc v) k)
      ℓ hℓ hSubmoduleMatrix_2 s
    have hb : coneToNNReal p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v k)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v k)) 0 =
        coneToNNReal p r N ω c k := by
      simp [coneToNNReal, ZeroFreeHalfPlane.Cone.toNNRealInProof_5, ZeroFreeHalfPlane.Cone.coneInProof_2]
    have hihImpl := ih hknImpl.le hy
    rw [memMapInvFunEq hsplit s, Finset.sum_range_succ]
    linarith

theorem coneRevLeRange (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, ZeroFreeHalfPlane.MeasurableCondition n (ω v)) (hc : ∀ v, ZeroFreeHalfPlane.MeasurableCondition n (c v))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S n (artinLSeries_21 r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, coneToNNReal p r N ω c j + radius (fibZMod p N y s) ^ 2 := by
  have h1 := coneRevLeSpan (D := D) S hZImpl indepInProof_43 N (fun v => artinLSeries_21 r (ω v) (c v))
    (fun v => hmHB (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (valueNonneg _) h1 2).trans
    (submoduleMatrixLeRange (D := D) S hW hZImpl indepInProof_43 N ω c hω hc ℓ hℓ s n le_rfl hy)

end ArtinLSeries.ProjectiveLineCones
