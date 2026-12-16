import P.TranscendenceValuations.DualDerivationBases.Fin
import P.TranscendenceValuations.DualDerivationBases.AlgebraicIndependent
import P.TranscendenceValuations.DualDerivationBases.DetLog
set_option autoImplicit false
open UniformBoundedness.Val

theorem UniformBounds.ValuationSurjectivePosIffTheory.coeffMembership (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformBounds.OverRelativeInequalityAtCondition :=
  UniformBounds.ValuationSurjectivePosIffTheory.IsAlgClosedLamCondition_2.existsEquivFinEval vEqZero uniformBounds valuationIff uniformBounds_2 fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => by
    obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, ValuationHeightToolkit.valueGroupInProof O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := UniformBoundedness.OverValuationCondition_3.algebraicIndependent k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (aevalEqProd D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (prodIdentity_21 ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [prodIdentity_21 ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuationPos p) m)]
