import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

private theorem subLeAdd_11 (hF : NumberFieldExpCondition_2) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : varLocalHeight (s - (N : 𝓞 F)) ≤ varLocalHeight s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, haddImpl, -⟩ := hF s (-(N : 𝓞 F))
  have realInProof_33 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexpImpl : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (realInProof_33.trans hexpImpl)
  rw [sub_eq_add_neg]
  linarith

private theorem aEqB_48 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1Impl, b2Impl⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem bGtRed : HeightTransferCondition_12 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.bGt.aevalEqAlgebraMap.red C
  have hValueEqZero_15 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : PrimePadicValNatCondition g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hValueEqZero_15)⟩
  have m1 := L.hMulGt hfg hg' S.hValuePos_2
  have differentiableOnEqExp : ∀ v, normFinrank (s - (N v : A.idealMvPowerSeries)) ≤ T := fun v =>
    (hF (s - (N v : A.idealMvPowerSeries)) 0).2.1.trans ((subLeAdd_11 hF s (C.le v)).trans hT)
  have prodEqMul := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.idealMvPowerSeries))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (differentiableOnEqExp v)
  have maxLeMaxRightMap : S.EvalGtNcardCondition 0 fun P : A.PrImpl => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (aEqB_48 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and maxLeMaxRightMap prodEqMul) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
