import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.MulEqPow
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsToAlgebraMkComplex
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ThetaCharacteristics.K

open Complex ComplexConjugate
open AlgebraicNumberSetting MvPolynomial
variable {κ N : ℕ} {ι : AlgebraicNumbers →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem xMemRange_2 {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := algebraMapEqAdd_3 (k := AlgebraicNumbers) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one AlgebraicNumbers x
      (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end ThetaCharacteristics.K
