module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure ClosedGrpOverSubData (M : FiniteMassSubmoduleSystem.{0} 𝔽) (T : ClosedSubmoduleSystem) where
  grpOver : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.IsPure (grpOver S) ∧ T.localRank (grpOver S) = FiniteMassSubmoduleSystem.rank S
  bot : ∀ {ι : Type} [Fintype ι], grpOver (⊥ : M.Sub ι) = ⊥
  directSumSubmodules : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver S).directSum (grpOver S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S ⊓ S'.comap (intMatrixCast 𝔽 t)) = grpOver S ⊓ (grpOver S').comap t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (grpOver S).map t ≤ grpOver (S.map (intMatrixCast 𝔽 t))

structure IsLocalRingIdealCondition (M : FiniteMassSubmoduleSystem.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  logLePow : ∀ N : ℕ, FiniteMassSubmoduleSystem.rank (S N) ≤ N * rk
  hLiftBound : ∀ N : ℕ, N * rk - dg ≤ FiniteMassSubmoduleSystem.rank (S N)
  hAddLeRk : ∀ N : ℕ, FiniteMassSubmoduleSystem.rank (S (N + 1)) - FiniteMassSubmoduleSystem.rank (S N) ≤ rk
  valueEqZero_177 : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).comap (intMatrixCast 𝔽 (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) (-u) N))
  evalLeUniv_2 : ∀ (N : ℕ) (u : ℤ), (S N).map (intMatrixCast 𝔽 (monomialRow ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  tendstoNhdsUniqueEq : ∀ u : ℤ, FiniteMassSubmoduleSystem.rank (fib u) = rk

variable {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem}

def aevalEqRange (b : ClosedGrpOverSubData M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.scale (-E) (b.grpOver S)

def relToReal_4 (b : ClosedGrpOverSubData M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (aevalEqRange b n E S) (aevalEqRange b T.o E S)).toReal

def lam (b : ClosedGrpOverSubData M T) (n : T.Sub Unit) (E : ℝ) (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((aevalEqRange b n E (G.S N)).map (monomialRow ((u, 1) : ℤ × ℤ) N)) (T.scale t n)).toReal

def rankLeMinpoly (b : ClosedGrpOverSubData M T) (n : T.Sub Unit) (E : ℝ) (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def elimSplit (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def matrixInProof_330 (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def matrixInProof_500 (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def matrixInProof_442 (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def matrixInProof_417 (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def factorialInProof_97 (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
