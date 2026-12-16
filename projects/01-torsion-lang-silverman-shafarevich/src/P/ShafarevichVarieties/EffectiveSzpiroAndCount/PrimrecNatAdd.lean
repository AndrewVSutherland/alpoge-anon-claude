import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer

set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl
namespace addSubgroupToAffine

theorem finrankEqSubmodule : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem cardEqAlgebraMap : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end addSubgroupToAffine

theorem primrecNatAdd : PrimrecFactorialCondition := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, addSubgroupToAffine.finrankEqSubmodule.comp hf hg, addSubgroupToAffine.cardEqAlgebraMap.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, addSubgroupToAffine.finrankEqSubmodule.to_comp.comp hf hg,
      addSubgroupToAffine.cardEqAlgebraMap.to_comp.comp hf⟩⟩

end SmoothHypersurfaces.EffectiveFormImpl
