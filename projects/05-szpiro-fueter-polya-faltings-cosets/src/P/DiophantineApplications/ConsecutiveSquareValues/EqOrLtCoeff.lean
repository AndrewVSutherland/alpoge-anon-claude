module
public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
public import P.DiophantineApplications.ConsecutiveSquareValues.InjectiveAlgebraMap
public import P.DiophantineApplications.ConsecutiveSquareValues.HpPrime2

public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial

private lemma fEqCoeff_3 {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (hdegImpl : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have hNatDegreeStrictBound : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, hdegImpl] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm hNatDegreeStrictBound, mul_one]

theorem eqOrLtCoeff : CorollariesCondition_228 := by
  intro G hG r hr f hf hdegImpl hpowImpl
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := injectiveAlgebraMap_12 f hf (by omega)
  rw [hdegImpl] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, fEqCoeff_3 hf hdegImpl hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := hdegImpl ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := hpowImpl i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (hpPrime r f g _ y hg h2 hgd hdegImpl hgf hfg hy hfi)

end Corollaries.EffectiveNumberFieldBounds
