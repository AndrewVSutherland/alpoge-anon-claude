module

public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
public import P.DiophantineApplications.ConsecutiveSquareValues.IsLocalizationIntegerNormalization
public import P.DiophantineApplications.ConsecutiveSquareValues.NatAbsPrimeFactors
public import P.DiophantineApplications.ConsecutiveSquareValues.HpPrime
public import P.DiophantineApplications.ConsecutiveSquareValues.HdiscCastRingHom

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm

private theorem primeCondition_21 {c a b m : ℤ} (h : PrimeCondition_19 c m) :
    PrimeCondition_19 (c * a * b) m := fun p hp hpmImpl hpD =>
  h p hp hpmImpl fun hpc => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem separableInProof_9 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem transLeNatDegreeZero {G G' : ℕ → ℕ} (hG : Lift G G') (hrunImpl : IsPrimitiveNatDegreeCondition G) :
    SeparableSquareValuesBound G' := by
  intro r hr f hfsImpl hfd hsq
  have liftInProof_38 : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have hRLeJ_2 : r < G' r := (hG.1.valuationStrictBound_2 r).trans_le liftInProof_38
  have rEqZero : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := SubmoduleConditionDetCondition.isLocalizationIntegerNormalization f rEqZero
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := hfsImpl.of_mul_right
  have hIsSquareEqBy (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have hcrImpl : c ∣ (r.factorial : ℤ) :=
    SubmoduleConditionDetCondition.natAbsPrimeFactors_7 r (G' r) c g hc hg hgd.le hRLeJ_2 hIsSquareEqBy
  refine hrunImpl r g c hg (by omega) hgd.le
    (SubmoduleConditionDetCondition.hdiscCastRingHom g (by omega) hgs) hc0 hcrImpl fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (primeCondition_21
      (SubmoduleConditionDetCondition.hpPrime_2 c _ hgi (hIsSquareEqBy i (by omega))))

theorem separableEvalComp : LiftCondition_176 := by
  intro G G' hG hrunImpl
  have hsq := transLeNatDegreeZero hG hrunImpl
  refine ⟨hsq, fun g hg hdegImpl a b hb hvalImpl => hsq 3 (by norm_num) _ (separableInProof_9 hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using hvalImpl i hi⟩
  rw [natDegree_comp, hdegImpl, mul_eq_left₀ (by norm_num)]
  compute_degree!

end Corollaries.EffectiveNumberFieldBounds
