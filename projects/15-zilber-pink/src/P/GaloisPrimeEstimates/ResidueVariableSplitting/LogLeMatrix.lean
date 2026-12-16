module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisReductionEstimates.UniformModularVariables.ResIdentity
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZModSubmodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.PiCommSMulCommClassTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane

theorem matrixBound_14 (w : PairMemDomUpperData) (P : Nat.Primes) (a b : w.A.M.F) :
    conePairing a b ≤ conePairing (w.A.reduceFiltration P a) (w.A.reduceFiltration P b) := by
  have h1 := integrableOnEqIoi a b
  have h2 := integrableOnEqIoi (w.A.reduceFiltration P a) (w.A.reduceFiltration P b)
  rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at h2
  have h3 := w.distBound_9 P a b
  have h4 := dist_nonneg (x := w.A.reduceFiltration P a) (y := w.A.reduceFiltration P b)
  nlinarith

theorem resIdentity_31 (w : PairMemDomUpperData) (P : Nat.Primes) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z) = entropyFiltration (w.A.res P) Z :=
  w.A.resIdentity_8 P (setoidKer h)

theorem submoduleMatrix_112 {Y : Type} [MulAction (↥mixedRenamingGroup) Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
    [IsIsometricSMul (↥mixedRenamingGroup) Y] [SMulCommClass (↥mixedRenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : Y}
    (hx : ResidueGeometry.IsFixedByStabilizer Z x) (hy : ResidueGeometry.IsFixedByStabilizer Z y) : ResidueGeometry.IsFixedByStabilizer Z (x ⊞₂ y) := by
  intro g hg
  rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem submoduleMatrix_117 {Y : Type} [MulAction (↥mixedRenamingGroup) Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
    [IsIsometricSMul (↥mixedRenamingGroup) Y] [SMulCommClass (↥mixedRenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x : Y}
    (hx : ResidueGeometry.IsFixedByStabilizer Z x) (c : ℝ≥0) : ResidueGeometry.IsFixedByStabilizer Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem eIdentity {Γ : Type} (g : ↥mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  funext ω
  simp [moveVar, Equiv.Perm.inv_def]

theorem indepInProof_29 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} (h : MutuallyIndependent Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.pairwiseGtDisjoint
  have h1 := (indepInProof (hI a) (hI b) (hd hab)).locInProof g⁻¹
  rwa [eIdentity, eIdentity] at h1

theorem submoduleIndep_2 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (α : σ) :
    IsUniformLocal (X α) ∧ IsUniformLocal (submoduleZMod_80 submoduleInProof_3 α) ∧ Indep (X α) (submoduleZMod_80 submoduleInProof_3 α) := by
  obtain ⟨hX, hW, hi⟩ := indepIff.mp indepInProof_38
  have hWcImpl : IsUniformLocal fun ω β => submoduleZMod_80 submoduleInProof_3 β ω :=
    ExportDependsOnTheory.submoduleIndep hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(iffCardSubmoduleIndep.mp hX).1 α, (iffCardSubmoduleIndep.mp hWcImpl).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [submoduleZMod_80, h]

theorem submoduleGt_96 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (α : σ) :
    IsUniformLocal (fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) ∧
      Indep (X α) (fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) := by
  obtain ⟨_, hWa, hi⟩ := submoduleIndep_2 indepInProof_38 α
  have h := Indep.mvPolynomialDvdAeval hWa hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem submoduleMatrixSubmodule_3 (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (β : σ) :
    ResidueGeometry.IsFixedByStabilizer (pairVariables (X β) (submoduleZMod_80 submoduleInProof_3 β)) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 β) := by
  obtain ⟨eqnsInProof_3, hsizeInProof_2, _⟩ := submoduleIndep_2 indepInProof_38 β
  have hB1 : IsDeterminedBy (X β) (pairVariables (X β) (submoduleZMod_80 submoduleInProof_3 β)) := fun ω ω' h => congrArg Prod.fst h
  have hB2 : IsDeterminedBy (submoduleZMod_80 submoduleInProof_3 β) (pairVariables (X β) (submoduleZMod_80 submoduleInProof_3 β)) := fun ω ω' h => congrArg Prod.snd h
  have frameInProof_3 : IsDeterminedBy (submoduleZMod_21 (Ω β) (v β) (X β)) (pairVariables (X β) (submoduleZMod_80 submoduleInProof_3 β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [submoduleZMod_21, h1]
  refine submoduleMatrix_112 (submoduleMatrix_112 (((hS β).aevalEqU eqnsInProof_3).mono hB1) (submoduleMatrix_117 ((submoduleMatrix_3 ?_).mono frameInProof_3) _))
    ((submoduleMatrix_3 hsizeInProof_2.1).mono hB2)
  exact eqnsInProof_3.1.rootSharpMordellConjecture fun ω ω' h => by simp only [submoduleZMod_21, h]

omit [∀ α, NeZero (v α)] in
theorem matrixBound_195 (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (α : σ) {Γ : Type} {Z : MixedSampleSpace → Γ}
    (hZImpl : IsDeterminedBy Z (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α))) :
    conePairing (entropyFiltration w.A.toGaussianGeometry Z) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ≤
      conePairing (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) (entropyFiltration w.A.toGaussianGeometry Z) := by
  rw [matrixIdentity (boxSum Finset.univ _)]
  refine le_trans (le_of_eq ?_) (matrixBound_2 _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (pairVariables (X β) (submoduleZMod_80 submoduleInProof_3 β)) Z :=
      (indepInProof_29 (submoduleGt_12 indepInProof_38) hβ).mono (fun _ _ h => h) hZImpl
    rw [matrixIdentity]
    exact (matrixIdentity_19 hind (submoduleMatrixSubmodule_3 w S hS indepInProof_38 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem logLeMatrix_6 (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      conePairing (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) := by
  obtain ⟨hOneStrictBound_4, hWa, hSubmoduleIndep_2⟩ := submoduleIndep_2 indepInProof_38 α
  obtain ⟨_, hTi⟩ := submoduleGt_96 indepInProof_38 α
  have hEqInProof_39 : IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [submoduleZMod_21, h]
  have hEX : IsDeterminedBy (submoduleInProof_2 P (lieLeNorm (X α))) (X α) := fun ω ω' h => by simp only [submoduleInProof_2, lieLeNorm, h]
  have h1 : conePairing (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) (S α (X α)) = 0 := by
    rw [matrixIdentity]
    exact (matrixIdentity_19 hTi ((hS α).aevalEqU hOneStrictBound_4)).2
  have h2 : conePairing (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k)
      ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) = 0 := by
    rw [matrixIdentity_2, (entropyFiltration_pair_and_orthogonal_of_indep (hTi.symm.mono (fun _ _ h => h) hEqInProof_39)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ conePairing (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k)
      (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) := by
    rw [matrixIdentity]
    exact logLeMatrix _ hWa (hOneStrictBound_4.1.rootSharpMordellConjecture hEX) (hSubmoduleIndep_2.symm.mono (fun _ _ h => h) hEX)
  have h4 := matrixBound (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) (S α (X α))
    ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
  have h5 := matrixBound (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α))
  unfold submoduleZModSubmodule_2
  linarith

theorem logLeMatrix_3 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      conePairing (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) := by
  obtain ⟨hOneStrictBound_4, hWa, hSubmoduleIndep_2⟩ := submoduleIndep_2 indepInProof_38 α
  have hEqInProof_39 : IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [submoduleZMod_21, h]
  have hOneIdentity_15 := zMod_54 (hq α) hOneStrictBound_4
  have hH : H (submoduleZMod_21 (Ω α) (v α) (X α)) = Real.log (v α) := by rw [hOneIdentity_15.H, ZMod.card]
  have h1 := matrixIdentity (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (S α (X α))
  have h2 : conePairing (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [matrixIdentity_2, matrixEqPow, radius_sq_entropyFiltration_eq_entropy hOneIdentity_15.1, hH]
    simp
  have h3 : conePairing (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) = 0 :=
    (entropyFiltration_pair_and_orthogonal_of_indep (hSubmoduleIndep_2.mono hEqInProof_39 (fun _ _ h => h))).2
  have h4 := matrixBound (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
  have h5 := matrixBound (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α))
  unfold submoduleZModSubmodule_2
  linarith

omit [∀ α, NeZero (q α)] in
theorem submoduleEqSpan_2 {K : Type} [Field K] (W : GaussianGeometry K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P]
    {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (siImpl : σ → ℝ≥0) :
    normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) (Sum.elim (fun p => 1 - siImpl p.2) fun α => (n : ℝ≥0) * (1 - siImpl α)) =
      boxSum Finset.univ fun α => (1 - siImpl α) • entropyFiltration W (fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - siImpl α)) • entropyFiltration W (submoduleZMod_21 (Ω α) (v α) (X α)) := by
  obtain ⟨hZImpl, -, -⟩ := submoduleInl hq indepInProof_38
  have hL := hZImpl.1
  have key : ∀ α, normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) ((1 - siImpl α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - siImpl α))) =
      (1 - siImpl α) • entropyFiltration W (fun ω k => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - siImpl α)) • entropyFiltration W (submoduleZMod_21 (Ω α) (v α) (X α)) := by
    intro α
    rw [addIdentity_48 W hK hZImpl hL, spanIdentitySmulApplyEq, singleIdentity_17,
      ← singleIdentity_15 W hK hZImpl hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [spanEqSum W hK hZImpl hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem logLeMatrix_2 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod (P : ℕ)} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3))
    (siImpl : σ → ℝ≥0) (hsi : ∀ α, siImpl α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry Z)) :
    ∑ α, (1 - (siImpl α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      conePairing (w.A.reduceFiltration P (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)))
        (normLeBoundedContinuousFunction (w.A.res P) (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3)
          (Sum.elim (fun p => 1 - siImpl p.2) fun α => (n : ℝ≥0) * (1 - siImpl α))) := by
  classical
  have hK : ∃ a : AlgebraicClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [submoduleEqSpan_2 (w.A.res P) hK hq indepInProof_38 siImpl]
  refine le_trans ?_ (matrixBound_2 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨hOneStrictBound_4, _, _⟩ := submoduleIndep_2 indepInProof_38 α
  have hBlockTriangularEqBy := (submoduleGt_96 indepInProof_38 α).1.1
  have hOneIdentity_15 := zMod_54 (hq α) hOneStrictBound_4
  have hMem_26 : IsDeterminedBy (fun ω k => submoduleInProof_2 (P : ℕ) (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k) (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : submoduleZMod_80 submoduleInProof_3 α ω = submoduleZMod_80 submoduleInProof_3 α ω' := congrArg Prod.snd h
      simp only [submoduleInProof_2, lieLeNorm, h1, h2]
  have hZV : IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [submoduleZMod_21, h1]
  have hvT : H (submoduleZMod_21 (Ω α) (v α) (X α)) ≤ T := by
    rw [hOneIdentity_15.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have mvPowerSeriesPderiv : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ mvPowerSeriesPderiv
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have ht1Impl := matrixBound_14 w P (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3))
    (entropyFiltration w.A.toGaussianGeometry fun ω k => submoduleInProof_2 (P : ℕ) (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k)
  have ht2Impl := matrixBound_14 w P (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3))
    (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
  rw [resIdentity_31 w P hBlockTriangularEqBy] at ht1Impl
  rw [resIdentity_31 w P hOneIdentity_15.1] at ht2Impl
  have hb1 := matrixBound_195 w (Ω := Ω) (v := v) S hS indepInProof_38 α hMem_26
  have hb2 := matrixBound_195 w (Ω := Ω) (v := v) S hS indepInProof_38 α hZV
  have hc1 := logLeMatrix_6 w (Ω := Ω) (v := v) S hS indepInProof_38 α
  have hc2Impl := logLeMatrix_3 w hq S indepInProof_38 α (n := n) (submoduleInProof_3 := submoduleInProof_3) (hpos α _ _ hOneIdentity_15.1 hvT)
  have hb := matrixBound (w.A.reduceFiltration P (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)))
    ((1 - siImpl α) • entropyFiltration (w.A.res P) fun ω k => submoduleInProof_2 (P : ℕ) (lieLeNorm (X α)) ω + submoduleZMod_80 submoduleInProof_3 α ω k)
    (((n : ℝ≥0) * (1 - siImpl α)) • entropyFiltration (w.A.res P) (submoduleZMod_21 (Ω α) (v α) (X α)))
  rw [matrixIdentity_2, matrixIdentity_2] at hb
  refine le_trans ?_ hb
  have hs : ((1 - siImpl α : ℝ≥0) : ℝ) = 1 - (siImpl α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have hs2Impl : (((n : ℝ≥0) * (1 - siImpl α) : ℝ≥0) : ℝ) = n * (1 - (siImpl α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, hs2Impl]
  have h0 : 0 ≤ 1 - (siImpl α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 ht1Impl)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans hc2Impl (le_trans hb2 ht2Impl)) (mul_nonneg hn0Impl h0)
  have e3Impl := mul_nonneg (mul_nonneg h0 hn0Impl) hκ₁
  nlinarith

end ZeroFreeHalfPlane.PiCommSMulCommClassTheory
