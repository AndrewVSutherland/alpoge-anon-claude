import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesRelCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesRelCondition

theorem matrixIdentity_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrixIdentity_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem supportMonomialEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinaryForms.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinaryForms.coordImpl R e i := by
  ext x c
  simp [BinaryForms.monomialRow, BinaryForms.coordImpl, Matrix.sum_apply, Fin.val_inj]

theorem supportMonomialBound_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinaryForms.piSubspace V).map (BinaryForms.coordImpl K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinaryForms.iffEquivIdentity V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticActionEqSum, BinaryForms.coordImpl, Fin.val_inj]

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes)

theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries) {S S' : (A.natDegreeNeEval_2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.idealMvPowerSeries) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natDegreeNeEval_2 ℓ).subIdentity_2, ← A.B.hGrpOverIdentity_2]
  exact (A.B.grpOver ℓ).mono le_top

theorem matrixLeV (a : A.idealMvPowerSeries) (V : A.M.Sub Unit) : V.map (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arithmeticActionEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

end PrimesRelCondition

open PrimesRelCondition in
theorem hsSub : ∀ (h : SupportMonomialStepCondition_2), PrimesRelCondition := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.grpOver ℓ ((E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natDegreeNeEval_2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.idealMvPowerSeries := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.idealMvPowerSeries := fun i => BinaryForms.coordImpl A.idealMvPowerSeries (j + 1) i * BinaryForms.symPowMatrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.grpOver ℓ (E.sections (j + 1))) ≤ A.B.grpOver ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SubmoduleSystem.Sub.monoIdentity _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.idealMvPowerSeries A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinaryForms.coordImpl A.idealMvPowerSeries (j + 1) i).map (algebraMap A.idealMvPowerSeries A.F) = BinaryForms.coordImpl A.F (j + 1) i := by
      ext x c
      simp [BinaryForms.coordImpl, apply_ite (algebraMap A.idealMvPowerSeries A.F)]
    have ht : mvPolynomialFractionRing (C i) * BinaryForms.symPowMatrix !![1, -(s : A.F); 0, 1] (j + 1) = BinaryForms.coordImpl A.F (j + 1) i := by
      rw [mvPolynomialFractionRing, Matrix.map_mul, hc, BinaryForms.matrixIdentity_35, Matrix.mul_assoc, ← BinaryForms.matrixIdentity_16, hg, BinaryForms.matrixEqOne_3,
        Matrix.mul_one]
    rw [SubmoduleSystem.Sub.hIdentity, ht]
    exact supportMonomialBound_2 _ i
  have logHeightLeFinrank : intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1) * BinaryForms.symPowMatrix g (j + 1) = 1 := by
      rw [← BinaryForms.matrixIdentity_16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinaryForms.matrixEqOne_3]
    have h0 : intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1)) = BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), 1) (j + 1) := by
      simpa [intMatrixCast] using BinaryForms.matrixIdentity_69 (Int.castRingHom A.idealMvPowerSeries) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1))
        = BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), 1) (j + 1) * BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1) * BinaryForms.symPowMatrix g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinaryForms.monomialRow (-s, 1) (j + 1) * BinaryForms.symPowMatrix g (j + 1) := by
          rw [BinaryForms.matrixIdentity_38]
          simp
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixIdentity_324]
  have key : (A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixInProof_101, logHeightLeFinrank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.idealMvPowerSeries)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.grpOver ℓ).mono ((matrixLeV A _ _).trans (L2Filtration.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixIdentity_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j) = (E.sections (j + 1)).map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (j + 1))) := by
    rw [RedDisjointEmptyLeftTheory.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [intMatrixCast] using (BinaryForms.matrixIdentity_69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) +
        (A.natDegreeNeEval_2 ℓ).T.rel ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) Y :=
        MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ = A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
