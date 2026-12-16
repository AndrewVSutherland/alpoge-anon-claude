import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesFormCondition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace ArithmeticAllDegreesFormCondition_74

theorem memIdeal {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : ArithmeticAllDegreesFormCondition_45 ℓ a b)
    (n : ℕ) :
    ArithmeticAllDegreesFormCondition_45 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem subMemIdeal_2 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem ptsLeEval {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem comonNe {A : SubmoduleMaskElimMaskData} (comonInProof : MatrixSubCondition_2 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.idealMvPowerSeries) (S : A.M.Sub ι) (hS : A.B.IsStepGenerated S) (ℓ : Nat.Primes) :
        A.B.relGrpOver_4 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := ptsLeEval fun p i => varLocalHeight (t p i)
  exact (comonInProof t S c ∅ hS hc hle).1 ℓ

theorem matrixBound_189 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natDegreeNeEval_2 ℓ).T.o ≤ subInProof_103 A ℓ a Z r :=
  le_sup_right

theorem eNNRealLeRel_4 (comonInProof_2 : PrimesSubCondition_17) (comonInProof_3 : PrimesSubCondition_8) (hVal : PrimesStepCondition_2) {A : SubmoduleMaskElimMaskData}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (ℓ : Nat.Primes) (s : A.idealMvPowerSeries) (Q e : ℕ)
    (a : Fin k → A.idealMvPowerSeries) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ ArithmeticAllDegreesFormCondition_72 ℓ (a v) (s - N v * Q))
    (hcoImpl : Pairwise fun v w => ArithmeticAllDegreesFormCondition_45 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e)
          (A.B.grpOver ℓ (C.E.sections e))) := by
  refine (Finset.sum_le_sum fun v _ => comonInProof_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact comonInProof_3 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => subInProof_103 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => memIdeal ℓ.2 (hcoImpl hvw) (2 * R))
    fun v => ⟨matrixBound_189 _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩

end ArithmeticAllDegreesFormCondition_74

open ArithmeticAllDegreesFormCondition_74 in
theorem subNeZeroLog : ArithmeticAllDegreesFormCondition_74 := by
  intro comonInProof_2 comonInProof_3 hVal cardCondition_67 cardCondition_68 cardCondition A k R H N z C s Q coreInProof_99 hNeInProof hQ hSMemQ
  obtain ⟨-, comonInProof⟩ := coreInProof_99
  set u : Fin k → A.idealMvPowerSeries := fun v => s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNeInProof v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.idealMvPowerSeries) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, subMemIdeal_2 hSMemQ _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hdivImpl, ha, hcoImpl, hx⟩ := cardCondition_67 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hdivImpl, hx, ?_⟩
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCondition A C s Q hNeInProof hQ
  set y := arithmeticAllDegreesForm_2 C s Q with hy
  have hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCondition A C s Q hNeInProof hQ
  have hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := comonNe comonInProof (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))
      (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := eNNRealLeRel_4 comonInProof_2 comonInProof_3 hVal C ℓ s Q (j + 1) (a ℓ)
        ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hcoImpl ℓ)
    rw [← (existsSmall j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (existsSmall j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (arithmeticAllDegreesForm_2 C s Q).firstMoment) * (R - (z v).firstMoment) - radius
      (arithmeticAllDegreesForm_2 C s Q).shiftByNegFirstMoment * radius (z v).shiftByNegFirstMoment ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := cardCondition_68 A (arithmeticAllDegreesForm_2 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (differentiableOnEqExp ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [SubmoduleMaskElimMaskData.dim]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField

variable {A : SubmoduleMaskElimMaskData} {ℓ : Nat.Primes}

private def subInProof_170 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (i : ℕ) : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.natDegreeNeEval_2 ℓ).T.o

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries)
    {S S' : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem subIdentityMonoLe (S : A.M.Sub Unit) : A.B.grpOver ℓ S ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [A.B.hGrpOverIdentity_2, ← (A.natDegreeNeEval_2 ℓ).subIdentity_2]
  exact (A.natDegreeNeEval_2 ℓ).realize.mono le_top

private theorem matrixIdentity_392 (b c : A.idealMvPowerSeries) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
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

private theorem isoBound (c : A.idealMvPowerSeries) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.natDegreeNeEval_2 ℓ).T.o ≤
    (A.natDegreeNeEval_2 ℓ).T.o := by
  have h := matrixBound_69 (ℓ := ℓ) c ⊤
  rwa [A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subIdentity_2] at h

private theorem existsEqAddOfLePowAddLe (a : A.idealMvPowerSeries) {i j : ℕ} (h : i ≤ j) : subInProof_170 A ℓ a j ≤
    subInProof_170 A ℓ a i := by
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
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
      (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have scalar : ∀ n : ℕ, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ S) (subInProof_170 A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [subInProof_170, A.B.hADistinct ℓ (a ^ n) S (pow_ne_zero n ha), padicValIntIdentity_6 a n]
    simp only [c, SubmoduleMaskElimMaskData.dim]
    ring_nf
  have hle : subInProof_170 A ℓ a (i + 1) ≤ subInProof_170 A ℓ a i :=
      existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have key := (A.natDegreeNeEval_2 ℓ).T.rel_add (A := A.B.grpOver ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.grpOver ℓ S ⊓ subInProof_170 A ℓ a i ⊓ subInProof_170 A ℓ a (i + 1) =
      A.B.grpOver ℓ S ⊓ subInProof_170 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.natDegreeNeEval_2 ℓ).T.rel_inf, (A.natDegreeNeEval_2 ℓ).T.rel_inf, ← e, (A.natDegreeNeEval_2 ℓ).T.rel_inf, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem eNNRealLeRel_8 (a : A.idealMvPowerSeries) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0) ≤
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U ⊓ subInProof_170 A ℓ a i)
        (A.B.grpOver ℓ (Z i) ⊔ subInProof_170 A ℓ a (i + 1)) := by
  set P := A.B.grpOver ℓ U ⊓ subInProof_170 A ℓ a i
  set Y := A.B.grpOver ℓ (Z i)
  set C := subInProof_170 A ℓ a (i + 1)
  have hvImpl : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ subInProof_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have triImpl := (A.natDegreeNeEval_2 ℓ).T.relBound_2 P (Y ⊓ subInProof_170 A ℓ a i ⊔ C) C
  rw [(A.natDegreeNeEval_2 ℓ).T.relIdentity, relEqENNReal_36 a ha U i, relEqENNReal_36 a ha (Z i) i] at triImpl
  have hmodImpl : Y ⊓ subInProof_170 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ subInProof_170 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.natDegreeNeEval_2 ℓ).T.rel P (Y ⊓ subInProof_170 A ℓ a i ⊔ C) = (A.natDegreeNeEval_2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.natDegreeNeEval_2 ℓ).T.relIdentity_3 ?_
    rw [hmodImpl, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ subInProof_170 A ℓ a i)]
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
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (existsEqAddOfLePowAddLe a h) _)
  have chain : ∀ n, (A.natDegreeNeEval_2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.natDegreeNeEval_2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.natDegreeNeEval_2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0) ≤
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace ArithmeticAllDegreesFormCondition_73
variable {A : SubmoduleMaskElimMaskData}

theorem supportMonomialLeLog {s : A.idealMvPowerSeries} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    varLocalHeight (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have listHeightLog_2 : house ((Q : A.idealMvPowerSeries) : A.F) = Q := by
    rw [show ((Q : A.idealMvPowerSeries) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1) () i : A.idealMvPowerSeries) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [BinaryForms.monomialRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.idealMvPowerSeries) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.idealMvPowerSeries) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [listHeightLog_2, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [varLocalHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1Impl) key)

theorem mulIdentity_230 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.idealMvPowerSeries) (b : Matrix κ ι A.idealMvPowerSeries) :
    mvPolynomialFractionRing (a * b) = mvPolynomialFractionRing a * mvPolynomialFractionRing b :=
  Matrix.map_mul

theorem matrixIdentity_108 {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast A.idealMvPowerSeries t) = intMatrixCast A.F t := by
  ext k i
  simp [intMatrixCast, mvPolynomialFractionRing]

theorem supportMonomialIdentity_17 (e : ℕ) : BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), (1 : A.idealMvPowerSeries)) e =
    intMatrixCast A.idealMvPowerSeries (BinaryForms.monomialRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [BinaryForms.monomialRow, intMatrixCast]

theorem submoduleSystemBound_5 (homogeneousComponentMemMove : IsCoprimeMatrixCondition) (himageInProof : ArithmeticAllDegreesFormCondition_28 A) {q : Nat.Primes} {n : A.X q}
    (matrixCondition_91 : A.B.MatrixCondition_4 q n) {s : A.idealMvPowerSeries} {Q j : ℕ} (hc : IsCoprime s (Q : A.idealMvPowerSeries))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relGrpOver_4 q (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) S ≠ ∞) :
    A.B.grpOverPrimes q S n ≤ A.B.grpOverPrimes q (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.grpOverPrimes q (S.map (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relGrpOver_4 q (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneousComponentMemMove A.idealMvPowerSeries s Q hc
  obtain ⟨hinv, logHeightLeFinrank, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := BinaryForms.monomialRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (mvPolynomialFractionRing (m (j + 1)))
  have ht' : t = intMatrixCast A.idealMvPowerSeries e₀ * m (j + 1) := by rw [logHeightLeFinrank, supportMonomialIdentity_17]
  have hfieldImpl : mvPolynomialFractionRing t = intMatrixCast A.F e₀ * mvPolynomialFractionRing (m (j + 1)) := by
    rw [ht', mulIdentity_230, matrixIdentity_108]
  have himage : (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) = S₁.map (intMatrixCast A.F e₀) := by
    rw [hfieldImpl, SubmoduleSystem.Sub.hIdentity]
  have hSubmoduleSystemIdentity_2 : (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : A.M.Sub Unit)).map (mvPolynomialFractionRing (m (j + 1))) =
      S₁ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfieldImpl, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
  have hS := himageInProof.1.hMulIdentity_2 q (m (j + 1)) (m' (j + 1)) S n hinv matrixCondition_91
  have hK := himageInProof.1.hMulIdentity_2 q (m (j + 1)) (m' (j + 1))
      (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : A.M.Sub Unit)) n
    hinv matrixCondition_91
  rw [hSubmoduleSystemIdentity_2] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.grpOver q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subEqBot]
  have hGrpOverIdentity_12 : A.B.grpOver q (S₁ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.grpOver q S₁ ⊓ SubmoduleSystem.Sub.comap e₀ ⊥ := by
    rw [A.B.grpOverIdentity, hbot]
  have hle : (A.B.grpOver q S₁).map e₀ ≤ A.B.grpOver q (S₁.map (intMatrixCast A.F e₀)) := by
    have h := A.B.matrixSub_2 q (intMatrixCast A.idealMvPowerSeries e₀) S₁
    rwa [A.B.matrixInProof_101, matrixIdentity_108] at h
  have hopImpl : A.B.op q t (A.B.grpOver q S) ≤ (A.B.grpOver q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrixInProof_101]
    exact SubmoduleSystem.Sub.monoIdentity _ (A.B.matrixSub_2 q _ S)
  have hrel : (A.natDegreeNeEval_2 q).T.rel (A.B.grpOver q (S₁.map (intMatrixCast A.F e₀))) ((A.B.grpOver q S₁).map e₀) ≤
      A.B.relGrpOver_4 q t S := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, himage]
    exact RelAddEdistTheory.relBound _ _ hopImpl
  have hmainImpl := ClosedSubmoduleSystem.submoduleSystemBound_2 e₀ (A.B.hGrpOverIdentity q S₁).1 (hGrpOverIdentity_12 ▸ (A.B.hGrpOverIdentity q _).1)
    (A.B.hGrpOverIdentity q (S₁.map (intMatrixCast A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [NumberFieldPrimesPlaceDegData.grpOverPrimes]
  rw [hGrpOverIdentity_12]
  linarith [ENNReal.toReal_mono hfin hrel]

end ArithmeticAllDegreesFormCondition_73

open ArithmeticAllDegreesFormCondition_73 in
theorem logInsert : ArithmeticAllDegreesFormCondition_73 := by
  intro homogeneousComponentMemMove A q n s Q j S 𝔓 himageInProof matrixCondition_91 hQ hc hs injectiveWord hq t
  obtain ⟨hNeInProof, hvol⟩ := himageInProof.2 t S (j * Real.log Q) (insert q 𝔓) injectiveWord
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => supportMonomialLeLog hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := submoduleSystemBound_5 homogeneousComponentMemMove himageInProof matrixCondition_91 hc S (hNeInProof q)
  have hlg : FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) ≤ 1 := by
    have h := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_unit, Nat.cast_one, one_mul, A.eNNRealLeMetric] at h
  have hPowLeJ_5 : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hPowLeJ_5 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degLog, logFinrank_10]
  push_cast at hvol ⊢
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
