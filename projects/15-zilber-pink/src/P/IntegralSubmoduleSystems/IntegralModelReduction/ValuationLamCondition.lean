module
public import P.BinaryFormInterpolation.RationalMapPullbacks.ResEqConst

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

def stepRes (c : SaturatedFiltration M) : SaturatedFiltration R where
  step a := Z.resInProof_4 (c.step a)
  fin := by
    have : (Set.range fun a => Z.resInProof_4 (c.step a)) = Z.resInProof_4 '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.resIdentity_11 (c.deg a)).1
  anti _ _ h := Z.resBound_2 (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.resEqConst, Z.redEqTop]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.resEqConst, Z.redEqBot]⟩

def resInProof_2 (c : SaturatedFiltration M) (p : AlgebraicClosureZMod P × AlgebraicClosureZMod P) : R.F := (Z.stepRes c).fiber p

def resSub_2 (𝔟 : SaturatedFamily M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e)

def valuationIdentity (𝔟 : SaturatedFamily M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : ℝ := q * 𝔟.rank - FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q)

def ValuationLamCondition (c : SaturatedFiltration M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : ℝ := ∫ a, Z.valuationIdentity (c.step a) x q

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
