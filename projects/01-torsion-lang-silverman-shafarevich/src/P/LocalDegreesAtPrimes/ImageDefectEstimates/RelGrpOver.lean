import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField

private abbrev matrixInProof_189 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem matrixIdentity_392 {R : Type} [CommRing R] (a b : R) : matrixInProof_189 (a * b) = matrixInProof_189 a * matrixInProof_189 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrixIdentity_791 {R : Type} [CommRing R] (a b : R) : matrixInProof_189 (a + b) = matrixInProof_189 a + matrixInProof_189 b := by
  ext i j
  simp

private theorem opSupSupEqRightLe (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries)
    {S S' : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem matrixBound_69 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixInProof_189 c) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U := by
  refine (A.B.matrixSub_2 ℓ _ U).trans ((A.B.grpOver ℓ).mono ?_)
  have e : mvPolynomialFractionRing (matrixInProof_189 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SubmoduleSystem.Sub.matrixLeS _ _ U).trans (SubmoduleSystem.Sub.matrixEqS U).le

private theorem grpOverIdentity_29 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) : A.B.grpOver ℓ (⊤ : A.M.Sub Unit) = (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [A.B.hGrpOverIdentity_2]
  exact (A.natDegreeNeEval_2 ℓ).subIdentity_2

private theorem subIdentityMonoLe (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.grpOver ℓ U ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [← grpOverIdentity_29 A ℓ]
  exact (A.B.grpOver ℓ).mono le_top

private theorem isoBound (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) :
    A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [← grpOverIdentity_29 A ℓ]
  exact matrixBound_69 A ℓ c ⊤

private theorem matrixEqGrpOver (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixInProof_189 (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ U) = A.B.grpOver ℓ U := by
  have e : matrixInProof_189 (m : A.idealMvPowerSeries) = intMatrixCast A.idealMvPowerSeries ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.grpOver ℓ U ∈ (A.natDegreeNeEval_2 ℓ).T.C Unit := (A.B.hGrpOverIdentity ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hvImpl : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrixInProof_101, A.B.normLeN ℓ _ hC _ hm0, hvImpl, Nat.cast_zero]
  exact ClosedSubmoduleSystem.sIdentity hC

private theorem matrixBound_173 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) {S : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit}
    (h : S ≤ (A.natDegreeNeEval_2 ℓ).T.o) : A.B.op ℓ (matrixInProof_189 c) S ≤ A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o :=
  opSupSupEqRightLe A ℓ _ h

private theorem grpOverBound_16 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (α β : A.idealMvPowerSeries) (hαβ : ArithmeticAllDegreesFormCondition_45 ℓ α β)
    (Y Z : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit) (hY : A.B.op ℓ (matrixInProof_189 α) (A.natDegreeNeEval_2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixInProof_189 β) (A.natDegreeNeEval_2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.grpOver ℓ U ≤ (A.B.grpOver ℓ U ⊓ Y) ⊔ (A.B.grpOver ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.idealMvPowerSeries) (W : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit), A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o ≤ W →
      A.B.op ℓ (matrixInProof_189 (d * c)) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrixBound_69 A ℓ _ U) ?_
    rw [mul_comm, matrixIdentity_392, A.B.op_mul]
    exact (matrixBound_173 A ℓ c ((matrixBound_69 A ℓ d U).trans (subIdentityMonoLe A ℓ U))).trans hW
  calc A.B.grpOver ℓ U = A.B.op ℓ (matrixInProof_189 (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ U) := (matrixEqGrpOver A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixInProof_189 (x * α) + matrixInProof_189 (y * β)) (A.B.grpOver ℓ U) := by rw [← matrixIdentity_791, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZImpl))

private theorem relIdentity_81 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (α β : A.idealMvPowerSeries) (hαβ : ArithmeticAllDegreesFormCondition_45 ℓ α β)
    (Y Z : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit) (hY : A.B.op ℓ (matrixInProof_189 α) (A.natDegreeNeEval_2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixInProof_189 β) (A.natDegreeNeEval_2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) Y + (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) Z =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (Y ⊓ Z) := by
  have cNePow := (A.natDegreeNeEval_2 ℓ).T.relIdentity_5 (A := A.B.grpOver ℓ U) (B := A.B.grpOver ℓ U) (a := A.B.grpOver ℓ U ⊓ Y)
    (b := A.B.grpOver ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.natDegreeNeEval_2 ℓ).T.rel_inf, (A.natDegreeNeEval_2 ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le (grpOverBound_16 A ℓ α β hαβ Y Z hY hZImpl U), zero_add] at cNePow
  rw [cNePow, ← (A.natDegreeNeEval_2 ℓ).T.rel_inf (A.B.grpOver ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem hmPrime {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : ArithmeticAllDegreesFormCondition_45 ℓ a b)
    (hc : ArithmeticAllDegreesFormCondition_45 ℓ a c) : ArithmeticAllDegreesFormCondition_45 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem oneLtNe {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : ArithmeticAllDegreesFormCondition_45 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem relGrpOver_8 : PrimesSubCondition_8 := by
  intro A ℓ k a Y X U hcoImpl hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixInProof_189 (∏ v ∈ s, a v)) (A.natDegreeNeEval_2 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hvImpl ih =>
      have hcop : ArithmeticAllDegreesFormCondition_45 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => hmPrime ℓ) (oneLtNe ℓ _)
          fun w hw => hcoImpl (fun e => hvImpl (e ▸ hw))
      rw [Finset.sum_insert hvImpl, Finset.inf_insert, Finset.prod_insert hvImpl, ih.1]
      refine ⟨relIdentity_81 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [matrixIdentity_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans (hY v).1
      · rw [mul_comm, matrixIdentity_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.natDegreeNeEval_2 ℓ).T.relBound _ (Finset.le_inf fun v _ => (hY v).2)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
