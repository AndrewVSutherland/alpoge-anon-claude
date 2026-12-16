module
public import P.ResidueConePoints.TransvectionCones.Matrix
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.InvValRightInvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem matrixEqOne_92 (r : ℕ) (u : ℤ) : (matrixInProof_53 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixInProof_53]
  · intro i l hli
    simp [matrixInProof_53, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def matrixInProof_727 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixInProof_53 r u).submatrix Prod.swap Prod.swap

theorem matrixEqOne_104 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (matrixInProof_727 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixInProof_53 r u)
  rw [matrixInProof_727, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [matrixEqOne_92]

theorem zModEqAevalIdentity_2 {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixInProof_727 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = aevalIdentity_6 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixInProof_727, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem zModEqOne_34 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixInProof_727 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixInProof_727 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixInProof_727 Φ r u)
    from rfl, ← RingHom.map_det, matrixEqOne_104, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem submoduleIndepToFunGt_4 {N : ℕ} [NeZero N] {E₁ E₂ : MixedSampleSpace → σ → ZMod N} (h : IsUniformLocal fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : IsUniformLocal fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  ExportDependsOnTheory.submoduleIndep h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem addGt_174 {N : ℕ} [NeZero N] {E₁ E₂ : MixedSampleSpace → σ → ZMod N} (h : IsUniformLocal fun o => (E₁ o, E₂ o)) :
    IsUniformLocal fun o => (E₁ o, E₁ o + E₂ o) :=
  ExportDependsOnTheory.submoduleIndep h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem spanEqCone_2 (S : PrimePowerFiltrationSystem D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → FinSignTypeAttributeData r)
    (hb : ∀ φ i, MeasurableCondition n (b φ i)) {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    (boxSum Finset.univ fun φ => Cone.lNeCard S n (b φ) fun o l => E o (φ, l)) =
      Cone.lNeCard S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), spanRange S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (hb q.1 q.2))
  rw [Cone.lNeCard, coneInProof_45.spanIdentity_15 hu]
  rfl

theorem coneIdentity_62 (S : PrimePowerFiltrationSystem D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : MixedSampleSpace → σ → ZMod (p ^ n)}
    (h : IsUniformLocal fun o => (F₁ o, F₂ o)) :
    Cone.lNeCard S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.lNeCard S n A (fun o => M *ᵥ F₂ o) =
      Cone.lNeCard S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.lNeCard S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [coneIdentity_49 S hA (submoduleIndepToFunGt_4 h M hM)]
  simp only [Matrix.mulVec_add]

theorem matrixCore_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ, MeasurableConditionCondition n (a φ)) {E₁ E₂ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : IsUniformLocal fun o => (E₁ o, E₂ o)) (v : SpecAlgebraicClosureCarrier) :
    ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E₁ v ⊞₂ ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E₂ v =
      ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E₁ v ⊞₂ ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold ShiftedCoefficientFamilies.coreInProof_5
  split_ifs with h7
  · have h₁ : IsUniformLocal E₁ := ExportDependsOnTheory.submoduleSubmoduleHA h
    have h₂ : IsUniformLocal E₂ := ExportDependsOnTheory.submoduleHASubmodule h
    have h₃ : IsUniformLocal fun o => E₁ o + E₂ o := ExportDependsOnTheory.submoduleHASubmodule (addGt_174 h)
    cases v with
    | none =>
      simp only [coneRev, coneRev_2]
      rw [spanEqCone_2 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        spanEqCone_2 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        spanEqCone_2 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), MeasurableCondition n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := coneIdentity_49 (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [coneRev, coneAevalIdentity]
      set M := (matrixInProof_727 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with hMdefImpl
      have hM : IsUnit M.det := by rw [hMdefImpl, zModEqOne_34]; exact isUnit_one
      have key : ∀ E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.lNeCard (w.sys P h7) n (a φ) fun o => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.lNeCard (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [hMdefImpl, zModEqAevalIdentity_2]
      have hu : ∀ {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, IsUniformLocal E → IsUniformLocal fun o => M *ᵥ E o :=
        fun hE => ExportDependsOnTheory.submoduleIndep hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, MeasurableCondition n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, spanEqCone_2 _ a hb (hu h₁), spanEqCone_2 _ a hb (hu h₂), spanEqCone_2 _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), MeasurableCondition n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := coneIdentity_62 (w.sys P h7) hA M hM h
      exact t1
  · rfl

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.InvValRightInvTheory
