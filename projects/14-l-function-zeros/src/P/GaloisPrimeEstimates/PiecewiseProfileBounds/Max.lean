module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

def prevImpl_2 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def toNNRealInProof_2 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((prevImpl_2 γ om i + om i) / 2 - e) 0

def toNNRealInProof_3 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def aevalIdentity_4 (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (toNNRealInProof_2 γ e om i + toNNRealInProof_3 e om i) / 2

def pairIdentity_3 (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (aevalIdentity_4 γ e)^[N] 0

end ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory
