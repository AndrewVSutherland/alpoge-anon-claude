module

public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeXPowCompTheory

open ArithmeticProofFramework

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def differentialEqAevalAeval (T : ClosedSubmoduleSystem) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => differentialEqAevalAeval T S r t ⊓ SubmoduleSystem.Sub.comap (r t) ⊥

theorem succComapSubmoduleMem (T : ClosedSubmoduleSystem) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    differentialEqAevalAeval T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.inf_comap_mem_C (r t) (differentialEqAevalAeval T S r t) ih ⊥ (T.bot_mem' κ)

theorem monotoneGtStep (T : ClosedSubmoduleSystem) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    differentialEqAevalAeval T S' r t ≤ differentialEqAevalAeval T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem rangeEqRel_2 (T : ClosedSubmoduleSystem) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((differentialEqAevalAeval T S r t).map (r t)) ((differentialEqAevalAeval T S' r t).map (r t)) +
      T.rel (differentialEqAevalAeval T S r n) (differentialEqAevalAeval T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [differentialEqAevalAeval]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (relIdentity_8 T (succComapSubmoduleMem T hS r n) (succComapSubmoduleMem T hS' r n) (monotoneGtStep T h r n) (r n)).symm

theorem rangeLeRel (T : ClosedSubmoduleSystem) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((differentialEqAevalAeval T S r t).map (r t)) ((differentialEqAevalAeval T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← rangeEqRel_2 T hS hS' h r n]
  exact le_self_add

end ArtinLSeries.NodeInterpolation.NodeXPowCompTheory
