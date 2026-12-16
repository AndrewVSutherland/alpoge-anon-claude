module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open scoped NumberField

namespace ArtinLSeries.ResidueInvariance.BijectiveOfFiniteAddRightCancelTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def expIdentitySubmodule_6 (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 (G.n - (j + 1)))
      (lieLeNorm b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * expIdentitySubmodule_6 G t y j))

theorem submoduleEqTop_38 (G : BasisPrimesNeZeroData b c) (top : MixedSampleSpace → 𝓞 L) (ω : MixedSampleSpace) (j : ℕ) :
    G.submoduleInProof_124 top j ω = expIdentitySubmodule_6 G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [BasisPrimesNeZeroData.submoduleInProof_124, expIdentitySubmodule_6, ih]

theorem succLeRflEq_3 (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : expIdentitySubmodule_6 G t y j = expIdentitySubmodule_6 G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [expIdentitySubmodule_6, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem subEqExpIdentity (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) {k : ℕ} (hk : k < G.n) :
    expIdentitySubmodule_6 G t y (G.n - k) = lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 k) (lieLeNorm b (y k) + G.π k * expIdentitySubmodule_6 G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem expIdentityIdentity_21 (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) {k : ℕ} (hk : k < G.n) :
    expIdentity_2 b (G.submoduleInProof_18 k) (expIdentitySubmodule_6 G t y (G.n - k)) = y k + expIdentity_2 b (G.submoduleInProof_18 k) (G.π k * expIdentitySubmodule_6 G t y (G.n - (k + 1))) := by
  rw [subEqExpIdentity G t y hk, zModIdentity_2, expIdentityIdentity, zModIdentity_2]

def expIdentitySubmodule_7 (G : BasisPrimesNeZeroData b c) (x : (k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def existsMatrixTrace (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) (x : (k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) : (k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k) :=
  fun k => expIdentity_2 b (G.submoduleInProof_18 k) (expIdentitySubmodule_6 G t (expIdentitySubmodule_7 G x) (G.n - k))

theorem injectiveInProof_125 (G : BasisPrimesNeZeroData b c) (t : 𝓞 L) : Function.Injective (existsMatrixTrace G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, expIdentitySubmodule_6 G t (expIdentitySubmodule_7 G x) (G.n - k) = expIdentitySubmodule_6 G t (expIdentitySubmodule_7 G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [existsMatrixTrace, subEqExpIdentity G t _ k.2, zModIdentity_2] at e ⊢
    rw [e]
  have keyImpl : ∀ k : Fin G.n,
      expIdentitySubmodule_6 G t (expIdentitySubmodule_7 G x) (G.n - (k + 1)) = expIdentitySubmodule_6 G t (expIdentitySubmodule_7 G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [existsMatrixTrace] at e
  rw [expIdentityIdentity_21 G t (expIdentitySubmodule_7 G x) k.2, expIdentityIdentity_21 G t (expIdentitySubmodule_7 G x') k.2, keyImpl k] at e
  have e' := add_right_cancel e
  simpa [expIdentitySubmodule_7, k.2] using e'

end ArtinLSeries.ResidueInvariance.BijectiveOfFiniteAddRightCancelTheory

namespace ArtinLSeries.ResidueInvariance.FstSurjectiveBijectiveOfFiniteTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance ArtinLSeries.ResidueInvariance.CardLeToExtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityGt_10 (w : PairMemDomUpperData L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (hValueEqZero_16 : ConstAlgebraMapMemCondition = G.R ∨ ∃ j < G.N, ConstAlgebraMapMemCondition = G.unpairPair j)
    (c' : ℤ) : IsUniformLocal fun o (k : Fin G.n) => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w c' ConstAlgebraMapMemCondition) k o) := by
  classical
  let E : MixedSampleSpace → ((k : Fin G.n) → expIdentity w.D (G.submoduleInProof_18 k)) := fun ω k => G.X k ω
  have hU : ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.pairVariables E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω)))) := G.valuationIdentity_2
  obtain ⟨hE, -, hI⟩ := ArithmeticProofFramework.ResidueGeometry.indepIff.1 hU
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep E ConstAlgebraMapMemCondition := by
    refine ArithmeticProofFramework.ResidueGeometry.Indep.mono hI (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule E) ?_
    intro ω ω' h
    rcases hValueEqZero_16 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : expIdentity w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → expIdentity w.D (G.submoduleInProof_18 k)) ≃ ((k : Fin G.n) → expIdentity w.D (G.submoduleInProof_18 k)) := fun z =>
    Equiv.ofBijective (BijectiveOfFiniteAddRightCancelTheory.existsMatrixTrace G ((c' : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) z))
      (BijectiveOfFiniteAddRightCancelTheory.injectiveInProof_125 G _).bijective_of_finite
  have hsh := (ArithmeticProofFramework.ResidueGeometry.Indep.mvPolynomialDvdAeval hE overIndep_2 e).1
  convert hsh using 1
  funext o k
  show expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w c' ConstAlgebraMapMemCondition) k o) =
    BijectiveOfFiniteAddRightCancelTheory.existsMatrixTrace G ((c' : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (ConstAlgebraMapMemCondition o)) (E o) k
  simp only [BijectiveOfFiniteAddRightCancelTheory.existsMatrixTrace, BasisPrimesNeZeroData.small, BijectiveOfFiniteAddRightCancelTheory.submoduleEqTop_38]
  congr 1
  exact BijectiveOfFiniteAddRightCancelTheory.succLeRflEq_3 G _ (by omega) (fun m _ hm => by simp [BijectiveOfFiniteAddRightCancelTheory.expIdentitySubmodule_7, hm, E])

end ArtinLSeries.ResidueInvariance.FstSurjectiveBijectiveOfFiniteTheory
