import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField

variable {A : SubmoduleMaskElimMaskData} {ℓ : Nat.Primes}

private def subInProof_170 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (i : ℕ) : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.natDegreeNeEval_2 ℓ).T.o

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries) {S S' : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem subIdentityMonoLe (S : A.M.Sub Unit) : A.B.grpOver ℓ S ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [A.B.hGrpOverIdentity_2, ← (A.natDegreeNeEval_2 ℓ).subIdentity_2]
  exact (A.natDegreeNeEval_2 ℓ).realize.mono le_top

private theorem matrixIdentity_392 (b c : A.idealMvPowerSeries) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem matrixIdentity_517 (c : A.idealMvPowerSeries) :
    mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [mvPolynomialFractionRing]

private theorem matrixBound_69 (c : A.idealMvPowerSeries) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ S) ≤ A.B.grpOver ℓ S := by
  refine (A.B.matrixSub_2 ℓ _ S).trans ((A.B.grpOver ℓ).mono ?_)
  rw [matrixIdentity_517]
  exact (SubmoduleSystem.Sub.matrixLeS _ _ S).trans_eq (SubmoduleSystem.Sub.matrixEqS S)

private theorem isoBound (c : A.idealMvPowerSeries) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.natDegreeNeEval_2 ℓ).T.o ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  have h := matrixBound_69 (ℓ := ℓ) c ⊤
  rwa [A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subIdentity_2] at h

private theorem existsEqAddOfLePowAddLe (a : A.idealMvPowerSeries) {i j : ℕ} (h : i ≤ j) : subInProof_170 A ℓ a j ≤ subInProof_170 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [subInProof_170, subInProof_170, pow_add, ← matrixIdentity_392, A.B.op_mul]
  exact opSupSupEqRightLe _ (isoBound _)

private theorem addBound_116 (a : A.idealMvPowerSeries) {Z : ℕ → A.M.Sub Unit} (hZImpl : Monotone Z) {i r : ℕ} (hi : i < r) :
    subInProof_103 A ℓ a Z r ≤ A.B.grpOver ℓ (Z i) ⊔ subInProof_170 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (existsEqAddOfLePowAddLe a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((matrixBound_69 _ _).trans ((A.B.grpOver ℓ).mono (hZImpl hj)))
  · exact le_sup_of_le_right ((opSupSupEqRightLe _ (subIdentityMonoLe _)).trans (existsEqAddOfLePowAddLe a hj))

private theorem padicValIntIdentity_6 (a : A.idealMvPowerSeries) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem relEqENNReal_36 (a : A.idealMvPowerSeries) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ S ⊓ subInProof_170 A ℓ a i) (subInProof_170 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteMassSubmoduleSystem.rank S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteMassSubmoduleSystem.rank S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have scalar : ∀ n : ℕ, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ S) (subInProof_170 A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [subInProof_170, A.B.hADistinct ℓ (a ^ n) S (pow_ne_zero n ha), padicValIntIdentity_6 a n]
    simp only [c, SubmoduleMaskElimMaskData.dim]
    ring_nf
  have hle : subInProof_170 A ℓ a (i + 1) ≤ subInProof_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have key := (A.natDegreeNeEval_2 ℓ).T.rel_add (A := A.B.grpOver ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.grpOver ℓ S ⊓ subInProof_170 A ℓ a i ⊓ subInProof_170 A ℓ a (i + 1) =
      A.B.grpOver ℓ S ⊓ subInProof_170 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.natDegreeNeEval_2 ℓ).T.rel_inf, (A.natDegreeNeEval_2 ℓ).T.rel_inf, ← e, (A.natDegreeNeEval_2 ℓ).T.rel_inf, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem eNNRealLeRel_8 (a : A.idealMvPowerSeries) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0) ≤
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U ⊓ subInProof_170 A ℓ a i)
        (A.B.grpOver ℓ (Z i) ⊔ subInProof_170 A ℓ a (i + 1)) := by
  set P := A.B.grpOver ℓ U ⊓ subInProof_170 A ℓ a i
  set Y := A.B.grpOver ℓ (Z i)
  set C := subInProof_170 A ℓ a (i + 1)
  have hvImpl : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ subInProof_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have triImpl := (A.natDegreeNeEval_2 ℓ).T.relBound_2 P (Y ⊓ subInProof_170 A ℓ a i ⊔ C) C
  rw [(A.natDegreeNeEval_2 ℓ).T.relIdentity, relEqENNReal_36 a ha U i, relEqENNReal_36 a ha (Z i) i] at triImpl
  have hmodImpl : Y ⊓ subInProof_170 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ subInProof_170 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.natDegreeNeEval_2 ℓ).T.rel P (Y ⊓ subInProof_170 A ℓ a i ⊔ C) = (A.natDegreeNeEval_2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.natDegreeNeEval_2 ℓ).T.relIdentity_3 ?_
    rw [hmodImpl, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ subInProof_170 A ℓ a i)]
  rw [hP] at triImpl
  refine le_trans ?_ (tsub_le_iff_right.2 triImpl)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hvImpl (FiniteMassSubmoduleSystem.valueNonneg_5 _))]
  rcases le_total (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem subAnti : PrimesSubCondition_17 := by
  intro A ℓ a Z r U ha hZImpl
  set X := subInProof_103 A ℓ a Z r
  set V := A.B.grpOver ℓ U
  set W : ℕ → (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit := fun i => V ⊓ (X ⊔ subInProof_170 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (existsEqAddOfLePowAddLe a h) _)
  have chain : ∀ n, (A.natDegreeNeEval_2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.natDegreeNeEval_2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.natDegreeNeEval_2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0) ≤
      (A.natDegreeNeEval_2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ subInProof_170 A ℓ a (i + 1) ≤ X ⊔ subInProof_170 A ℓ a i :=
      sup_le_sup_left (existsEqAddOfLePowAddLe a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ subInProof_170 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.natDegreeNeEval_2 ℓ).T.rel_inf]
    refine (eNNRealLeRel_8 a ha Z i U).trans ((A.natDegreeNeEval_2 ℓ).T.relBound_11 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (addBound_116 a hZImpl hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : subInProof_170 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.natDegreeNeEval_2 ℓ).T.rel (W 0) (W r) = (A.natDegreeNeEval_2 ℓ).T.rel (W 0) X := by
    refine (A.natDegreeNeEval_2 ℓ).T.relIdentity_3 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have hvImpl : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hvImpl (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.natDegreeNeEval_2 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.natDegreeNeEval_2 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.natDegreeNeEval_2 ℓ).T.relBound_3 inf_le_left X

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
