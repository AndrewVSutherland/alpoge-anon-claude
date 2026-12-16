module
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def idealMemAdjoin {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2

def row {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) : Matrix Unit D R :=
  fun _ c => f (b c)

def matrixInProof_108 {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

def matrixInProof_214 {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* AlgebraicClosureZMod P

def Pair.isPrimeIffEval (p : Pair O) : Ideal O := RingHom.ker p.ι

theorem ringHomMembership {P : Nat.Primes} (ι : O →+* AlgebraicClosureZMod P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

def ValuationCondition (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

def logIdeal_5 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

abbrev expIdentity (D : Type) (q : ℕ) : Type := D → ZMod q

def lieLeNorm (b : Module.Basis D ℤ O) {q : ℕ} (x : expIdentity D q) : O := ∑ c, ((x c).val : ℤ) • b c

def IsFrobeniusRankInvariant (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (AlgebraicClosureZMod P)) (S : A.M.Sub κ),
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map t)

end ZeroFreeHalfPlane.Field
