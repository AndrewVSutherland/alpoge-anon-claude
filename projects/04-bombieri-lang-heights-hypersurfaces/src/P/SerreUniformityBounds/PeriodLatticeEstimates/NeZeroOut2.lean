module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement

namespace PeriodPairPrimeCondition

theorem zModEqMul_10 (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem zModEqAdd_16 (Λ : PeriodPair) (p : ℕ) [NeZero p] (measureInProof_22 ν₁ α β : ℤ) (k : ℕ) :
    elimCexp_2 Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(measureInProof_22 : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * measureInProof_22)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (measureInProof_22 : ZMod p) = ((-(k * measureInProof_22) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [elimCexp_2, elimCexp, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, zModEqMul_10 p, zModEqMul_10 p, zModEqMul_10 2, zModEqMul_10 2]
  push_cast
  field_simp
  ring

end PeriodPairPrimeCondition

theorem neZeroOut_5 : PeriodPairPrimeCondition := by
  intro Λ p _ measureInProof_22 ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [PeriodPairPrimeCondition.zModEqAdd_16, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
