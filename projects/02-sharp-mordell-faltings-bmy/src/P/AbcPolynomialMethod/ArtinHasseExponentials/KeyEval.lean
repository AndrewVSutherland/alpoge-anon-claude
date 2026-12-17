import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

namespace SubmoduleLatticeHomCondition

variable {α L : Type} [CompleteRankLattice L]

theorem evalIdentity_298 (Θ : LatticeHom L L) (s : α → L) (x : submoduleInProof_6 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [submoduleInProof_6.eval]
  | sup x y hx hy => simp [submoduleInProof_6.eval, hx, hy]
  | inf x y hx hy => simp [submoduleInProof_6.eval, hx, hy]

theorem evalBoundInProof_24 {s t : α → L} (x : submoduleInProof_6 α) (h : x.ForAllDataInProof fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [submoduleInProof_6.eval, submoduleInProof_6.ForAllDataInProof] using h
  | sup x y hx hy =>
    simp only [submoduleInProof_6.ForAllDataInProof] at h
    simpa [submoduleInProof_6.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [submoduleInProof_6.ForAllDataInProof] at h
    simpa [submoduleInProof_6.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem forAllData_15 {p q : α → Prop} (x : submoduleInProof_6 α) (h : x.ForAllDataInProof p) (hpq : ∀ a, p a → q a) : x.ForAllDataInProof q := by
  induction x with
  | atom a => simpa [submoduleInProof_6.ForAllDataInProof] using hpq a (by simpa [submoduleInProof_6.ForAllDataInProof] using h)
  | sup x y hx hy =>
    simp only [submoduleInProof_6.ForAllDataInProof] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [submoduleInProof_6.ForAllDataInProof] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end SubmoduleLatticeHomCondition

open SubmoduleLatticeHomCondition in
theorem keyEval_2 (h : SubmoduleTendstoCondition_2) : SubmoduleLatticeHomCondition := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → L2Filtration L), (∀ ε > 0, RealValuedLattice.val (x.eval fun a => (g a).step (b a)) ≤
      RealValuedLattice.val (x.eval fun a => (f a).step (b a - ε))) →
      RealValuedLattice.val (x.eval fun a => (g a).step (b a)) ≤ RealValuedLattice.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hvalImpl, hallImpl⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      evalBoundInProof_24 x (forAllData_15 x hallImpl fun a ha => (ha (b a)).1)
    rw [← hvalImpl, evalIdentity_298]
    exact RealValuedLattice.strict.monotone hle
  · obtain ⟨Θ, hvalImpl, hallImpl⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [evalIdentity_298]
      exact evalBoundInProof_24 x (forAllData_15 x hallImpl fun a ha => (ha (b a)).2)
    exact (RealValuedLattice.strict.monotone hle).trans_eq (hvalImpl _)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
