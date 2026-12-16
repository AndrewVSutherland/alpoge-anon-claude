import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem matrixIdentity_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem matrixIdentity_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem supportMonomialEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinaryForms.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinaryForms.coordImpl R e i := by
  ext x c
  simp [BinaryForms.monomialRow, BinaryForms.coordImpl, Matrix.sum_apply, Fin.val_inj]

private theorem supportMonomialBound_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinaryForms.piSubspace V).map (BinaryForms.coordImpl K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinaryForms.iffEquivIdentity V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticActionEqSum, BinaryForms.coordImpl, Fin.val_inj]

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes)

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries) {S S' : (A.natDegreeNeEval_2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.idealMvPowerSeries) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natDegreeNeEval_2 ℓ).subIdentity_2, ← A.B.hGrpOverIdentity_2]
  exact (A.B.grpOver ℓ).mono le_top

private theorem matrixLeV (c : A.idealMvPowerSeries) (V : A.M.Sub Unit) : V.map (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arithmeticActionEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrixLeGrpOver (c : A.idealMvPowerSeries) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) ≤ A.B.grpOver ℓ V :=
  (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono (matrixLeV A _ _))

private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ V) = A.B.grpOver ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) = intMatrixCast A.idealMvPowerSeries ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvImpl : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixInProof_101, A.B.normLeN ℓ _ (A.B.hGrpOverIdentity ℓ V).1.1 _ hm0, hvImpl, Nat.cast_zero,
    ClosedSubmoduleSystem.sIdentity (A.B.hGrpOverIdentity ℓ V).1.1]

private theorem matrixIdentity_822 (c d : A.idealMvPowerSeries) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.idealMvPowerSeries) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ V)) := by rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) := by rw [← matrixIdentity_387, mul_comm, h]

theorem subStep : PrimesStepCondition_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.idealMvPowerSeries := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.idealMvPowerSeries := !![1, (N v : A.idealMvPowerSeries); 0, 1] with hg
  set subringMvPolynomial_2 : Fin e → Matrix Unit (Fin e) A.idealMvPowerSeries := fun i => BinaryForms.coordImpl A.idealMvPowerSeries e i * BinaryForms.symPowMatrix g e with hCf
  have hG : C.E.sections e ≤ (BinaryForms.piSubspace fun j : Fin e => Z j).map (BinaryForms.symPowMatrix (intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinaryForms.piSubspace fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (BinaryForms.symPowMatrix (C.E.g v) e) :=
      iInf_le (fun w => (BinaryForms.piSubspace fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (BinaryForms.symPowMatrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.existsIsUnitFactorial v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (subringMvPolynomial_2 i) (A.B.grpOver ℓ (C.E.sections e)) ≤ A.B.grpOver ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SubmoduleSystem.Sub.monoIdentity _ hG).trans ?_))
    have hgn : intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v)) * g.map (algebraMap A.idealMvPowerSeries A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinaryForms.coordImpl A.idealMvPowerSeries e i).map (algebraMap A.idealMvPowerSeries A.F) = BinaryForms.coordImpl A.F e i := by
      ext x c
      simp [BinaryForms.coordImpl, apply_ite (algebraMap A.idealMvPowerSeries A.F)]
    have ht : mvPolynomialFractionRing (subringMvPolynomial_2 i) * BinaryForms.symPowMatrix (intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))) e = BinaryForms.coordImpl A.F e i := by
      rw [mvPolynomialFractionRing, Matrix.map_mul, hc, BinaryForms.matrixIdentity_35, Matrix.mul_assoc, ← BinaryForms.matrixIdentity_16, hgn, BinaryForms.matrixEqOne_3,
        Matrix.mul_one]
    rw [SubmoduleSystem.Sub.hIdentity, ht]
    exact supportMonomialBound_2 _ i
  have logHeightLeFinrank : BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) * subringMvPolynomial_2 i := by
    have h1 : BinaryForms.symPowMatrix !![1, -(N v : A.idealMvPowerSeries); 0, 1] e * BinaryForms.symPowMatrix g e = 1 := by
      rw [← BinaryForms.matrixIdentity_16]
      have : g * !![1, -(N v : A.idealMvPowerSeries); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinaryForms.matrixEqOne_3]
    calc BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e
        = BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e * BinaryForms.symPowMatrix !![1, -(N v : A.idealMvPowerSeries); 0, 1] e * BinaryForms.symPowMatrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = BinaryForms.monomialRow (u, (Q : A.idealMvPowerSeries)) e * BinaryForms.symPowMatrix g e := by
          rw [BinaryForms.matrixIdentity_38]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixIdentity_324]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcmImpl : ∀ i : ℕ, ((m ^ i : ℕ) : A.idealMvPowerSeries) * (u ^ i * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [logHeightLeFinrank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.idealMvPowerSeries)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLe A ℓ _ (coef i)).trans ?_
  rw [matrixIdentity_822 A ℓ _ _ (hm' i) (hcmImpl i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixIdentity_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.grpOver ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixIdentity_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
