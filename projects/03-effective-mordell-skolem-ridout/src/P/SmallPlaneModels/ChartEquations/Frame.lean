module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  hValueNeZero_10 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def transcendentalEqFinrank : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def RelIndexCondition (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def AddSubmonoidTotalDegreeCondition (D : ℕ) (u : K) : Prop :=
  η.RelIndexCondition u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def aevalIdentity_20 (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def aevalIdentityTrace (u : K) : F[X] := η.aevalIdentity_20 (Algebra.trace F⟮η.T⟯ K u)

def rangeMonomial (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.transcendentalEqFinrank + 1), monomial j (η.aevalIdentity_20 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem trivEqPow (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem trivIdentity_2 (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [trivEqPow, pow_add]; ring

theorem injectiveTriv (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.hValueNeZero_10)

theorem valuePos_52 : 0 < η.transcendentalEqFinrank := finrank_pos

end Frame

end Arithmetic.CurveReduction
