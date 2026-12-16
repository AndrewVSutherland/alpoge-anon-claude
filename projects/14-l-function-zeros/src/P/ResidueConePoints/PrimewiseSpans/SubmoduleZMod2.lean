module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem matrixEqOne_9 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixInProof_53 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixInProof_53]
  · intro i j hij
    simp only [matrixInProof_53]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def zMod_69 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (matrixInProof_53 r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [matrixEqOne_9]; exact isUnit_one))).toEquiv

theorem zModEqAevalIdentity_5 {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    zMod_69 r s Z = aevalIdentity_6 s Z := rfl

theorem aevalIdentityGt {n r : ℕ} {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (s : ZMod (p ^ n)) :
    IsUniformLocal fun ω => aevalIdentity_6 s (Z ω) :=
  ExportDependsOnTheory.submoduleIndep hZImpl (zMod_69 r s)

theorem evalAddMonoidHomZModGt_2 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hF : IsUniformLocal F) (α : σ) : IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

def submoduleZMod_115 {n r : ℕ} {𝔅 : Type} (Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    MixedSampleSpace → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => aevalIdentity_6 (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem submoduleZMod_111 {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (t : ℤ) : IsUniformLocal (submoduleZMod_115 Z t) :=
  ExportDependsOnTheory.submoduleIndep hZImpl ((Equiv.piCongrRight fun _ => zMod_69 r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem existsSubmoduleZModImpMono (S : PrimePowerFiltrationSystem D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (T : 𝔅 → FinSignTypeAttributeData r) (hT : ∀ β, MeasurableConditionCondition n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ β, coneAevalIdentity S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, SubmoduleMatrixSubmoduleSize x := by
  have hF := submoduleZMod_111 hZImpl t
  obtain ⟨ℒ, coneInProof_45, hmem, hN, -⟩ := S.matrixEqZero_5 (n := n) (E := fun q ω => submoduleZMod_115 Z t ω q) hF
  refine ⟨ℒ, coneInProof_45, fun β => ?_, fun x hx => (hN x hx).2.impMono hF.1⟩
  unfold coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
  exact ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanMembership coneInProof_45 fun i _ => hmem (β, i) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (hT β i))

theorem coneRevEqZero_2 (S : PrimePowerFiltrationSystem D) {n r : ℕ} (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (hZImpl : IsUniformLocal Z)
    (w : SpecAlgebraicClosureCarrier) : coneRev S n (0 : FinSignTypeAttributeData r) Z w = 0 := by
  cases w with
  | none =>
    simp only [coneRev, coneRev_2, ZeroFreeHalfPlane.Cone.lNeCard]
    exact spanEqZero_3 fun i _ => ZeroFreeHalfPlane.Cone.valueEqZero_37 S (evalAddMonoidHomZModGt_2 hZImpl i)
  | some v =>
    simp only [coneRev, coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
    exact spanEqZero_3 fun i _ => ZeroFreeHalfPlane.Cone.valueEqZero_37 S (evalAddMonoidHomZModGt_2 (aevalIdentityGt hZImpl _) i)

theorem spanGt_8 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (T : 𝔅 → FinSignTypeAttributeData r) (hT : ∀ β, MeasurableConditionCondition n (T β))
    (s : Finset 𝔅) (t : ℤ) : SubmoduleMatrixSubmoduleSize (boxSum s fun β => coneAevalIdentity S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, coneInProof_45, hmem, hMatrixNonneg_4⟩ := existsSubmoduleZModImpMono S hZImpl T hT t
  exact hMatrixNonneg_4 _ (ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanMembership coneInProof_45 fun β _ => hmem β)

theorem spanIdentity_132 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (T : 𝔅 → FinSignTypeAttributeData r) (hT : ∀ β, MeasurableConditionCondition n (T β))
    (β : 𝔅) (t : ℤ) :
    boxSum Finset.univ (fun β' => coneAevalIdentity S n (T β') (fun ω => Z ω β') t) =
      coneAevalIdentity S n (T β) (fun ω => Z ω β) t ⊞₂ boxSum (Finset.univ.erase β) fun β' => coneAevalIdentity S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, coneInProof_45, hmem, -⟩ := existsSubmoduleZModImpMono S hZImpl T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_61 coneInProof_45 (Finset.notMem_erase β _) fun i _ => hmem i

end ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory
