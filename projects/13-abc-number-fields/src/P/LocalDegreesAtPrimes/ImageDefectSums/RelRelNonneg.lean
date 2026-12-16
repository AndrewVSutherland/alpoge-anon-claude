import P.LocalDegreesAtPrimes.ImageDefectSums.ArithmeticAllDegreesFormCondition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace SubSummableCondition

theorem matrixEqRel (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.relGrpOver ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumberFieldPrimesPlaceDegData.relGrpOver, cast, A.B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]

theorem primesENNRealDistinct_2 (A : SubmoduleMaskElimMaskData) {U U' : A.M.Sub Unit} (hU : A.SubGenBotBotMemCases U) (hU' : A.SubGenBotBotMemCases U') :
    A.B.primesENNReal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ :=
  A.dg.summable _ _ (SubmoduleSystem.GeneratedBy.directSumSubmodules hU hU')

theorem eNNRealOfRealNe {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summableGtLog_6 {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end SubSummableCondition

open SubSummableCondition in
theorem finSummable : SubSummableCondition := by
  intro A U U' hU hU'
  have h := primesENNRealDistinct_2 A hU hU'
  simp only [NumberFieldPrimesPlaceDegData.primesENNReal, matrixEqRel] at h
  exact ⟨eNNRealOfRealNe h, summableGtLog_6 h⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

theorem hUInsert (h : SubSummableCondition) : PrimesSubCondition_16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold NumberFieldPrimesPlaceDegData.boundConditionPrimesLog NumberFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework

namespace PrimesSubCondition_15

theorem relIdentity_58 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.relIdentity X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.relIdentity Y W,
    sup_comm X W, T.relIdentity_9 (le_sup_right : W ≤ Y ⊔ W) X]

end PrimesSubCondition_15

theorem grpOverMono : PrimesSubCondition_15 := by
  intro A ℓ a U U' ha
  have hY : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U := (A.B.grpOver ℓ).mono inf_le_left
  have hY' : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U' := (A.B.grpOver ℓ).mono inf_le_right
  have split := PrimesSubCondition_15.relIdentity_58 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o)
  rw [A.B.hADistinct ℓ a U ha, A.B.hADistinct ℓ a _ ha] at split
  have finite : (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U)
      (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at real
  calc A.B.relToReal_2 ℓ a U U'
      ≤ ((A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U)
          (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.natDegreeNeEval_2 ℓ).T.relBound _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RealValuedLattice.rel U U' := by
        rw [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, mul_sub]
        linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace PrimesSubCondition_13

theorem toRealBound_2 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem relNeTop {A₀ : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelAddEdistTheory.relBound _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end PrimesSubCondition_13

open PrimesSubCondition_13 in
theorem hUUnfoldMap : SubSummableCondition → PrimesSubCondition_13 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold NumberFieldPrimesPlaceDegData.relToReal_2 NumberFieldPrimesPlaceDegData.relGrpOver_2
  exact toRealBound_2 (AddNeTopToRealLeAddTheory.relBound_23 _ _ _ _)
    (relNeTop A.B ℓ ha U V) (relNeTop A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSubCondition_14
variable {T : ClosedSubmoduleSystem}

theorem relBound_14 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBound_2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBound_7 X Y Y') le_rfl

theorem relBound_35 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (cNePow : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.relIdentity_5 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.relIdentity, T.relIdentity, ← sup_sup_distrib_right, T.relIdentity,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.relIdentity, ← cNePow, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.relBound_3 le W)
  have triImpl := T.relBound_2 B (S ⊔ S') W
  rw [key, add_comm] at triImpl
  exact (ENNReal.add_le_add_iff_right fin).1 triImpl

end PrimesSubCondition_14

open PrimesSubCondition_14 in
theorem hUScalar (hb : PrimesSubCondition_11) (h : SubSummableCondition) : PrimesSubCondition_14 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.hADistinct ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * FiniteMassSubmoduleSystem.rank S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have cNePow : (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FiniteMassSubmoduleSystem.rank_sup_add_rank_inf]
  have hSubRel : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.grpOver ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.relBound _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.relBound_2 (A.B.grpOver ℓ V)
      ((A.B.grpOver ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.grpOver ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (relBound_14 _ _ _) (relBound_35 ((A.B.grpOver ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) cNePow)))
  rw [← hb A ℓ U U'] at bound
  unfold NumberFieldPrimesPlaceDegData.relToReal_2 NumberFieldPrimesPlaceDegData.relGrpOver_2
  rw [← ENNReal.toReal_add (hSubRel _ _) (hSubRel _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm

namespace PrimesSubCondition_18

private theorem relIdentity_58 {T : ClosedSubmoduleSystem} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.relIdentity B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.relIdentity, sup_comm B,
    T.relIdentity_9 le_sup_right]

private theorem eNNRealLeRel_3 {T : ClosedSubmoduleSystem} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relIdentity_58 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using AddNeTopToRealLeAddTheory.relBound_23 B S S' (S' ⊔ W)

end PrimesSubCondition_18

open PrimesSubCondition_18 in
theorem hUMatrix (h : SubSummableCondition) : PrimesSubCondition_18 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.grpOver ℓ U' ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_right
  have hGrpOverIdentity_13 : A.B.grpOver ℓ U ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_left
  have key := eNNRealLeRel_3 (S := A.B.grpOver ℓ U) le hc (FiniteMassSubmoduleSystem.valueNonneg_5 U')
      (A.B.hADistinct ℓ a (U ⊔ U') ha)
    (A.B.hADistinct ℓ a U' ha)
  have hRelNeHU : T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelDistinct : T.rel (A.B.grpOver ℓ U) (A.B.grpOver ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.relBound_3 hGrpOverIdentity_13 _).trans (T.relBound _ le_sup_right))
    exact (A.B.hADistinct ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelDistinct, hRelNeHU⟩),
    ENNReal.toReal_add hRelDistinct hRelNeHU] at key
  rw [RealValuedLattice.relEqSub_2, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  exact key

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm

namespace NumberFieldPrimesCondition_4

theorem logEqIndepCondition (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValIntEqPadicValNat (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem logIdentity_17 {z : ℤ} (hz : z ≠ 0) : intLogHeight z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [intLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end NumberFieldPrimesCondition_4

open NumberFieldPrimesCondition_4 in
theorem logIdeal_2 : NumberFieldPrimesCondition_4 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have differentiableOnEqExp : normFinrank a = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [normFinrank, logIdentity_17 hz, logEqIndepCondition, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValIntEqPadicValNat, mul_div_assoc]
  refine ⟨differentiableOnEqExp, ?_⟩
  rw [normFinrankPadicValInt, differentiableOnEqExp]
  by_cases hq : q ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hvImpl : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValIntEqPadicValNat]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hvImpl]
    simp

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace ArithmeticAllDegreesFormCondition_54

theorem logNonneg_5 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end ArithmeticAllDegreesFormCondition_54

open ArithmeticAllDegreesFormCondition_54 in
theorem relRelNonneg : ArithmeticAllDegreesFormCondition_54 := by
  intro le errCondition A q a U U' ha
  have hsum := (errCondition A.F q a ha).1
  have hrel : 0 ≤ RealValuedLattice.rel U U' := RealValuedLattice.relNonneg U U'
  refine ⟨?_, ?_⟩
  · unfold NumberFieldPrimesPlaceDegData.indepConditionNorm
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold NumberFieldPrimesPlaceDegData.indepConditionNorm
    calc _ ≤ ∑ ℓ ∈ (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                RealValuedLattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (logNonneg_5 ℓ a) hrel)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end
