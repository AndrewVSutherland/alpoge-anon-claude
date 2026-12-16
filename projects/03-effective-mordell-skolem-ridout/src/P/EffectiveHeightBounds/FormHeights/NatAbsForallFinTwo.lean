module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem natAbsForallFinTwo : UnivGcdCondition_6 := by
  refine ⟨fun a h0 hg i => ?_, logEqZero_11⟩
  have h1 : a 1 = -a 0 := by omega
  have hallImpl : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [hallImpl i, hallImpl j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end Arithmetic.Roth.Subspace
