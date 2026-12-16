module
public import P.ResidueConePoints.TransvectionCones.MatrixBound
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

open Matrix ArithmeticProofFramework.PrimePowerModules

private theorem matrixEqOne_93 (r : ℕ) (u : ℤ) : (matrixInProof_53 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixInProof_53]
  · intro i l hli
    simp [matrixInProof_53, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def matrixInProof_866 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixInProof_53 r u).submatrix Prod.swap Prod.swap

private theorem matrixEqOne_84 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (matrixInProof_866 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixInProof_53 r u)
  rw [matrixInProof_866, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [matrixEqOne_93]

private theorem zModEqAevalIdentity_4 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = aevalIdentity_6 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixInProof_866, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem submoduleIndepToFunGt {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : MixedSampleSpace → σ → ZMod N} (hE : IsUniformLocal E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    IsUniformLocal fun ω => M *ᵥ E ω :=
  ExportDependsOnTheory.submoduleIndep hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem zModEqOne_33 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixInProof_866 Φ r u)
    from rfl, ← RingHom.map_det, matrixEqOne_84, map_one]

private theorem spanUniv_31 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ i, MeasurableCondition n (a φ i))
    {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) (u : ℤ) :
    (boxSum Finset.univ fun φ => Cone.lNeCard S n (a φ) fun ω => aevalIdentity_6 (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.lNeCard S n (fun q => a q.1 q.2) fun ω => (matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : IsUniformLocal fun ω => (matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    submoduleIndepToFunGt hE _ (by rw [zModEqOne_33]; exact isUnit_one)
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ :=
    S.matrixEqZero_5 (E := fun q ω => ((matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), spanRange S n (a q.1 q.2)
      (fun ω => ((matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha q.1 q.2))
  rw [Cone.lNeCard, coneInProof_45.spanIdentity_15 hu]
  refine spanIdentity fun φ _ => ?_
  rw [Cone.lNeCard]
  refine spanIdentity fun i _ => ?_
  simp only [zModEqAevalIdentity_4]

theorem matrixMatrix_13 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ i, MeasurableCondition n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : MeasurableCondition n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (u : ℤ)
    {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E (some u)) (entropyFiltration (w.core P).W' V) ≤
      conePairing (Cone.lNeCard (w.sys P hP) n (fun _ => s) E) (entropyFiltration (w.core P).W' V) := by
  have finiteIndexInProof_17 : ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E (some u) = Cone.lNeCard (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (matrixInProof_866 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [ShiftedCoefficientFamilies.coreInProof_5, hP, ↓reduceDIte]
    exact spanUniv_31 (w.sys P hP) a ha hE u
  rw [finiteIndexInProof_17]
  have key := ArtinLSeries.MatrixDimDimData.zModLeMatrix_6 (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (matrixInProof_866 Φ r u)
    (by rw [matrixEqOne_84, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
