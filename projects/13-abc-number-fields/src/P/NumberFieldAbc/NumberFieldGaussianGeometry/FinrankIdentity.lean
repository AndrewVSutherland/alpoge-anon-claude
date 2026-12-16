import P.NumberFieldAbc.NumberFieldGaussianGeometry.Matrix3
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.NonemptyArakelovDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem evalDistinctIdentity_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : ArithmeticGaussianGeometry.rationalImage (matrixInProof_293 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [ArithmeticGaussianGeometry.rationalImage, matrixIdentity_313 ω E.b E.b_eq (ι := ι), ← E.st.map, SubmoduleSystem.Sub.smulMemMapSmulEq (IsUnit.mk0 _ ha'),
    SubmoduleSystem.Sub.matrixEqS]

private theorem submoduleSystemEqBot_5 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : intMatrixCast ℚ (matrixInProof_293 ω ι b) * intMatrixCast ℚ (matrixInProof_293 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : intMatrixCast ℚ (matrixInProof_293 ω ι b * matrixInProof_293 ω ι a) =
        intMatrixCast ℚ (matrixInProof_293 ω ι b) * intMatrixCast ℚ (matrixInProof_293 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrixIdentity_342, mul_comm, ← hb, matrixIdentity_294]
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_293 ω ι a)) (SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_293 ω ι b)) ⊥) :=
        SubmoduleSystem.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by
        rw [SubmoduleSystem.Sub.comapEqV, hinv, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (IsUnit.mk0 _ hN), SubmoduleSystem.Sub.comapIffValuation_4]

theorem mulEqAdd_20 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι (a * b)) (E.st.e ι S) =
      A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S) + A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι b) (E.st.e ι S) := by
  have h := ArithmeticGaussianGeometry.relEqEvalDistinct ℓ (matrixInProof_293 ω ι a) (matrixInProof_293 ω ι b) (E.st.e ι S)
  rw [evalDistinctIdentity_15 E S hb, ArithmeticGaussianGeometry.restrictedKernel, submoduleSystemEqBot_5 ha, inf_bot_eq, ArithmeticGaussianGeometry.subEqBot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← matrixIdentity_342] at h
  exact h

theorem eNNRealIdentity_6 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S)) := by
  have h1 : intMatrixCast ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [intMatrixCast, Matrix.one_apply]
  rw [matrixIdentity_294, ArithmeticGaussianGeometry.localImageDefectENNReal_zsmul ℓ hq, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ (Matrix.one_mul 1), zero_add, ArithmeticGaussianGeometry.rationalImage, h1,
    SubmoduleSystem.Sub.matrixEqS, E.st.logLeNatAbs, Fintype.card_fin]

theorem topDistinct (hS : A.IsStepGenerated (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  exact ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ hS)

theorem finrankIdentity_17 (char : NumberFieldNormFinrankCondition_2) (hS : A.IsStepGenerated (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.globalImageDefect (matrixInProof_293 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S * normFinrank a := by
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  have hlg : FiniteMassSubmoduleSystem.rank (E.st.e ι S) = finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S := by rw [E.st.logLeNatAbs, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := logLeAdd_3 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FiniteMassSubmoduleSystem.rank (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.globalImageDefect (matrixInProof_293 ω ι x) (E.st.e ι S)) (FiniteMassSubmoduleSystem.rank (E.st.e ι S)) C (FiniteMassSubmoduleSystem.valueNonneg_5 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [ArithmeticGaussianGeometry.globalImageDefect]
    rw [← (ArithmeticGaussianGeometry.summableGtLog (d.summable _ _ hS)).tsum_add (ArithmeticGaussianGeometry.summableGtLog (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.toRealIdentity, mulEqAdd_20 E S p hx hy,
      ENNReal.toReal_add (topDistinct E S hS p x) (topDistinct E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himgImpl := d.rationalImage (matrixInProof_293 ω ι x) (E.st.e ι S) hS (injectiveMatrix_15 ω hx)
    rw [evalDistinctIdentity_15 E S hx] at himgImpl
    have h1 := hC₁ x hx
    have h2 := cardBound_11 (matrixInProof_293 ω ι x)
    have h3 : FiniteMassSubmoduleSystem.rank (E.st.e ι S) * Real.log (maxEntryNatAbs (matrixInProof_293 ω ι x)) ≤ FiniteMassSubmoduleSystem.rank (E.st.e ι S) * (varLocalHeight x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FiniteMassSubmoduleSystem.valueNonneg_5 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : intMatrixCast ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [intMatrixCast, Matrix.one_apply]
    have h0 : A.globalImageDefectENNReal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1Impl : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.globalImageDefect (matrixInProof_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [ArithmeticGaussianGeometry.primesENNRealIdentity (d.summable _ _ hS), matrixIdentity_294, ArithmeticGaussianGeometry.primesENNRealIdentity_2 hq, h0, zero_add, ArithmeticGaussianGeometry.rationalImage, h1,
      SubmoduleSystem.Sub.matrixEqS, ENNReal.toReal_ofReal (mul_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _) (Real.log_nonneg hq1Impl)), intLogHeight,
      max_eq_right hq1Impl]

end Arithmetic.AllDegreesForm
