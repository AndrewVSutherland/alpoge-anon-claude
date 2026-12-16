module
public import P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
import P.Framework.DyadicCycleBound.SumProductFormulas.RangeIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

def powEqHasAntidiagonal (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

abbrev snocLast (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def submoduleInProof_37 {i d : ℕ} (φ : snocLast i d → F) : submoduleInProof_3 := ∏ j : Fin (i + 1), mono j (powEqHasAntidiagonal d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma submoduleLePow_7 (hD : 2 ^ d ≤ D) (φ : snocLast i d → F) : idealEqLog D (submoduleInProof_37 φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [submoduleInProof_37] using PrimeCharPCondition_11.prodLeCard_3 (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (powEqHasAntidiagonal d fun t => φ (j, t))) fun j => by
      have h1 : ((normedFieldEqNorm fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ powStrictBound fun t => φ (j, t)
      refine (monoBound (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [powEqHasAntidiagonal] <;> linarith [Nat.cast_nonneg (α := ℤ) (normedFieldEqNorm fun t => φ (j, t))]

lemma submoduleInProof_257 (φ : snocLast i d → F) : CoeffSupportCondition 0 (i + 1) (submoduleInProof_37 φ) :=
  CoeffSupportCondition.inlMemInr fun j _ => monoInProof_3 _ (Nat.zero_le _) j.isLt

lemma monoEqFinsupp {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = normEqCastGt (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, normEqCastGt, AddMonoidAlgebra.prod_single]

lemma monoIdentity_9 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : submoduleInProof_3) := by
  cases s <;> simp [mono]

def ackBound (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encardLeB (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : snocLast i d) : F := valuationLeOne (d + 1) (ackBound d c p a.1) a.2

lemma ackBoundIdentity_2 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    normedFieldEqNorm (fun t => encardLeB d c p (j, t)) = ackBound d c p j := by
  show normedFieldEqNorm (valuationLeOne (d + 1) (ackBound d c p j)) = _
  refine kIdentity ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [ackBound, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [ackBound, Fin.snoc_castSucc]; omega

lemma encardBound (h : c + m < 2 ^ d) : (encardLeB (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : ackBound d c p j = ackBound d c q j := by
    rw [← ackBoundIdentity_2 h p j, ← ackBoundIdentity_2 h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [ackBound, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma submoduleEqMono (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    submoduleInProof_37 (encardLeB d c p) = normEqCastGt (matrixInProof_384 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [submoduleInProof_37, powEqHasAntidiagonal, ackBoundIdentity_2 h, Fin.prod_univ_castSucc, ackBound, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [monoEqFinsupp, matrixInProof_384]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem existsSignTypeSubmodule {w : submoduleInProof_3} (hD : 0 < D) (hn : idealEqLog D w ≤ 2 ^ m) (he : CoeffSupportCondition 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (snocLast i d → F) → SignType, MatrixFinsuppCondition i (∑ φ, submoduleInProof_37 φ * (β φ : submoduleInProof_3)) w := by
  obtain ⟨b, hb⟩ := indicatorIdentity_2 (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e heImpl j hj => ⟨⟨j, (he e heImpl j hj).2⟩, rfl⟩
  have hi := encardBound (i := i) (m := m) h
  let β := Function.extend (encardLeB (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => submoduleInProof_37 (encardLeB d (D * m) p) * ((b p.1 p.2 : SignType) : submoduleInProof_3))
    (fun φ => submoduleInProof_37 φ * (β φ : submoduleInProof_3)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, submoduleEqMono h, mul_assoc, ← monoIdentity_9] using hb

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
