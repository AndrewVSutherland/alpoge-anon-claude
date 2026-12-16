module

public import P.GaloisGaussianGeometry.BaseGeometryExistence.Pair
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

structure LogCondition_3 where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  ForAllDataFrameCondition : ℕ
  hPBound_2 : 2 ≤ P
  hValuePos_10 : 0 < w
  hOneLeR : 1 ≤ r
  hValuePos_25 : 0 < ForAllDataFrameCondition

namespace LogCondition_3

variable (S : LogCondition_3)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def AlgSpanBoundCondition (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def cardOnePoint : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance instNeZero_14 : NeZero S.P := ⟨by have := S.hPBound_2; omega⟩

instance instNeZero_11 : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.hValuePos_10).ne'⟩

instance instNeZero_16 (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance instNeZero_15 (j : ℕ) : NeZero (S.AlgSpanBoundCondition j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.hValuePos_10) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance instNeZero_10 : NeZero S.cardOnePoint := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance instNeZero_18 : NeZero S.ForAllDataFrameCondition := ⟨S.hValuePos_25.ne'⟩

instance instNeZero_9 (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end LogCondition_3

variable {D : Type} [Fintype D] [DecidableEq D]

structure RedData (S : LogCondition_3) (D : Type) [Fintype D] [DecidableEq D] where
  submoduleExpIdentity_2 : MixedSampleSpace → expIdentity D S.Ω
  V : MixedSampleSpace → expIdentity D S.cardOnePoint
  A : MixedSampleSpace → (j : Fin S.r) → expIdentity D (S.N (j + 1))
  U : MixedSampleSpace → Fin S.r → expIdentity D S.ForAllDataFrameCondition
  valuationIdentity_2 : IsUniformLocal fun ω => (submoduleExpIdentity_2 ω, V ω, A ω, U ω)

def expIdentity_12 (q : ℕ) {n : ℕ} (x : expIdentity D n) : expIdentity D q := fun c => (((x c).val : ℕ) : ZMod q)

def mapDivAlgebraMapEq (P m : ℕ) {n : ℕ} (x : expIdentity D n) : expIdentity D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def mulEqSubmonoid (j : ℕ) : ℤ := (-1) ^ j

def signType (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace RedData

variable {S : LogCondition_3} (L : RedData S D)

def posOfNeZero (j : ℕ) (ω : MixedSampleSpace) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → MixedSampleSpace → D → ℤ
  | 0 => fun ω c => ((L.submoduleExpIdentity_2 ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - signType S.P j (L.posOfNeZero j ω c) (T j ω c)) / S.P

def X (j : ℕ) : MixedSampleSpace → expIdentity D (S.N j) := fun ω c => ((L.posOfNeZero j ω c + mulEqSubmonoid j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : MixedSampleSpace → expIdentity D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : MixedSampleSpace → expIdentity D S.P := fun ω c => ((L.posOfNeZero j ω c + mulEqSubmonoid j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : MixedSampleSpace → expIdentity D (S.AlgSpanBoundCondition j) := fun ω c => ((L.posOfNeZero j ω c / S.P + L.posOfNeZero (j + 1) ω c : ℤ) : ZMod (S.AlgSpanBoundCondition j))

def finrankBound (k : ℕ) : MixedSampleSpace → expIdentity D (S.P ^ k) := fun ω => expIdentity_12 (S.P ^ k) (L.submoduleExpIdentity_2 ω)

end RedData

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory
