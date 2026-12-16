import P.LocalDegreesAtPrimes.ImageDefectBasics.SubDegCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.DataResCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms SubmoduleSystem.Sub

namespace DegLamCondition
variable (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degIdentity_8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGaussianGeometry.IsStepGenerated S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (reindexMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) fun k i hi => by
      simp only [reindexMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degEqZero_3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGaussianGeometry.IsStepGenerated S := eq S ▸ SubmoduleSystem.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS)
  rw [eq (SubmoduleSystem.Sub.map _ _), ← eq S, A.dg.directSumSubmodules S S hS hS] at h
  linarith

theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGaussianGeometry.IsStepGenerated (S j)) →
    A.dg.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGaussianGeometry.IsStepGenerated (S j)) → A.dg.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degIdentity_8 A ((Equiv.refl ι).prodCongr e) (SubmoduleSystem.GeneratedBy.productSubmodules fun j => hS (e j)) fun x => ?_
    rw [submoduleSystemIff, submoduleSystemIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero_3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGaussianGeometry.IsStepGenerated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.directSumSubmodules _ _ (hS none) (SubmoduleSystem.GeneratedBy.productSubmodules hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degIdentity_8 A e (SubmoduleSystem.GeneratedBy.directSumSubmodules (hS none) (SubmoduleSystem.GeneratedBy.productSubmodules hS')) fun x => ?_
    rw [submoduleSystemIff, directSumSubmodulesIffInl, submoduleSystemIff, Option.forall]
    rfl

theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGaussianGeometry.IsStepGenerated (U j)) :
    A.dg.deg (BinaryForms.piSubspace U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine degIdentity_8 A (Equiv.uniqueProd ι Unit) (SubmoduleSystem.GeneratedBy.productSubmodules h) fun x => ?_
  rw [submoduleSystemIff, BinaryForms.iffEquivIdentity]
  rfl

theorem iocIdentity_5 (y : A.M.F) {R : ℕ} (hy : IsIntegerStepWithin y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.asIdealEqP (y.step ((R : ℝ) - j)) := by
  rw [SubmoduleMaskElimMaskData.D, hy.stepEqIoc A.asIdealEqP A.degEqZero A.degEqZero_2,
    RedDisjointEmptyLeftTheory.iocEqRange R fun a => A.asIdealEqP (y.step a)]

end DegLamCondition

open DegLamCondition in
theorem lamDegIdentity : DegLamCondition := by
  intro A k E
  rw [RedDisjointEmptyLeftTheory.lam, degIdentity_3 A (U :=
      fun i : RedDisjointEmptyLeftTheory.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocIdentity_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace LogFinrankLogCondition

theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxEntryNatAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold maxEntryNatAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem existsMvPolynomialAeval {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z)
    {s : A.idealMvPowerSeries}
    (hs : ∀ v, s ≠ N v) : C.E.subalgebraMvPolynomial ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.natDegreeNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinaryForms.Data.natDegreeNeEval, C.E.cast v, C.existsIsUnitFactorial v, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem rangeLeDeg_2 (step : SubBigOperatorsTheory.DegLogCondition) (zero : SubBigOperatorsTheory.SubDegCondition_2) {A : SubmoduleMaskElimMaskData} {k : ℕ}
    (E : A.B.SupportMonomialDataMatrixDegData k)
    (s : A.idealMvPowerSeries) (hp : E.subalgebraMvPolynomial ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.asIdealEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperatorsTheory.subInProof_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem logBound_31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end LogFinrankLogCondition

open LogFinrankLogCondition in
theorem fiberSumMap : SubBigOperatorsTheory.SupportMonomialCondition_3 → SubBigOperatorsTheory.RangeMatrixCondition → SubBigOperatorsTheory.SubDegCondition_2 →
    SubBigOperatorsTheory.DegLogCondition →
    SubBigOperatorsTheory.SubDegCondition_3 → SubBigOperatorsTheory.PrimesLogCondition_2 → LogFinrankLogCondition := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := existsMvPolynomialAeval C hs
  have hR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.valueNonneg_4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logInProof_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGaussianGeometry.IsStepGenerated (C.E.sections (2 * C.E.sumR)) :=
      (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalIdentity_6 := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperatorsTheory.subInProof_80 at rangeEqSub
    push_cast at rangeEqSub aevalIdentity_6 idealIdentity
    rw [hx] at rangeEqSub aevalIdentity_6 idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeInProof
      rw [not_nonempty_iff] at hNeInProof
      simp [BinaryForms.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2Impl := Real.log_two_gt_d9
    have differentiableOnEqExp := logBound_31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logInProof_6
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace DataResCondition_3

theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end DataResCondition_3

open DataResCondition_3 in
theorem pairwiseSubDivisibility : DataResCondition_3 := by
  intro A k R H N z C π hP
  have hNeInProof : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => intMatrixCast _ (C.E.existsIsUnitFactorial v), fun v => ?_, fun v w hvw e => hNeInProof hvw ?_,
    fun v => A.resInProof π (C.E.z v), C.E.R, fun v => A.supportMonomialRes π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgebraicClosureZMod π.1) (π.1 : ℕ)]
    simp only [intMatrixCast, Matrix.map_apply, C.existsIsUnitFactorial, PrimesMassTheory.existsIdealMvPolynomial] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DataResCondition
variable {A : SubmoduleMaskElimMaskData}

theorem redBound (π : A.PrImpl) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries)
    (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolynomialFractionRing t)) ≤ (A.B.red π S).comap (t.map π.finrankBound) := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SubmoduleSystem.Sub.comapSubmoduleLeB _ _))

theorem redLeLam (π : A.PrImpl) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedDisjointEmptyLeftTheory.lam z R) ≤ RedDisjointEmptyLeftTheory.lam (fun v => A.resInProof π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBound π (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolynomialFractionRing (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolynomialFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0) π.finrankBound =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem resBound {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k}
    (h : E.ResCondition π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedDisjointEmptyLeftTheory.lamIdentity_7 E.toData E.cast E.one, RedDisjointEmptyLeftTheory.lamIdentity_7 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := redBound π (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) (RedDisjointEmptyLeftTheory.lam E.z E.R)
  have e₁ : mvPolynomialFractionRing (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) =
      intMatrixCast A.F (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) := by
    ext i j
    simp [mvPolynomialFractionRing, intMatrixCast]
  have e₂ : (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)).map π.finrankBound =
      intMatrixCast _ (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) := by
    ext i j
    simp [intMatrixCast]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SubmoduleSystem.Sub.monotoneSetoid _ (redLeLam π E.z E.R))

theorem relBound_16 {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k}
    (h : E.ResCondition π E') (s : A.idealMvPowerSeries)
    (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow (π.finrankBound s, 1) e) : (A.finrankBound π).M.Sub Unit)
      (A.polynomialIdentity π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤
          FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinaryForms.matrixIdentity_69, mvPolynomialFractionRing, BinaryForms.matrixIdentity_69, map_one, map_one] at low
  refine (RealValuedLattice.relBound _ low).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e), ← FiniteMassSubmoduleSystem.relEqSub (resBound E h e)]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)

theorem existsMvPolynomialAeval {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E')
    {s : A.idealMvPowerSeries}
    (hs : E'.subalgebraMvPolynomial (π.finrankBound s, 1)) : E.subalgebraMvPolynomial ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.existsIsUnitFactorial v 0 0 : A.idealMvPowerSeries) * s + (E.existsIsUnitFactorial v 0 1 : A.idealMvPowerSeries) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinaryForms.Data.natDegreeNeEval, E.cast v, intMatrixCast] using h₀
  simpa [BinaryForms.Data.natDegreeNeEval, h.1 v, intMatrixCast] using congrArg π.finrankBound int

end DataResCondition

open DataResCondition in
theorem distLeRange : DataResCondition := by
  intro A k E π E' s h hs'
  have hp := existsMvPolynomialAeval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinaryForms.Data.sumR, h.2.2, BinaryForms.Data.sumR]
  have hx : StepLogCondition (E'.ringHomBound (π.finrankBound s, 1)) 1 E.sumR :=
    supportMonomialIff.2 (hCardLeR ▸ E'.stepIdentityUnusedVariablesEq hs' ▸ E'.onePointInfty hs'.1)
  have hy : StepLogCondition (A.resInProof π (E.ringHomBound ((s : A.F), 1))) 1 E.sumR :=
    supportMonomialIff.2 (SubmoduleMaskElimMaskData.supportMonomialRes π (E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1))
  have mean : (E'.ringHomBound (π.finrankBound s, 1)).firstMoment = (A.resInProof π (E.ringHomBound ((s : A.F), 1))).firstMoment := by
    rw [SubmoduleMaskElimMaskData.resIdentity_2, ← E.stepIdentityUnusedVariablesEq hp, ← E'.stepIdentityUnusedVariablesEq hs', E.sumIdentity_3 hp.1, E'.sumIdentity_3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SubmoduleMaskElimMaskData.resIdentity_2 π (E.z v)
  have l1 : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, 1)).step a)
      ((A.resInProof π (E.ringHomBound ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
    rw [integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedDisjointEmptyLeftTheory.iocEqRange _
      fun a => RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, 1)).step a) ((A.resInProof π (E.ringHomBound ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SubmoduleMaskElimMaskData.resEqRed, RedDisjointEmptyLeftTheory.stepEqAdd E.toData hp, ← hCardLeR,
        RedDisjointEmptyLeftTheory.stepEqAdd E' hs']
    exact relBound_16 E h s _
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DataResCondition_2

theorem pairIdentity_8 {A : SubmoduleMaskElimMaskData} (π : A.PrImpl) (s : A.idealMvPowerSeries) : homogeneousCoords (onePointSubfield_2 (π.2 s)) =
    (Pair.finrankBound π s, 1) := by
  simp [onePointSubfield_2, homogeneousCoords, Pair.finrankBound, WittVector.constantCoeff_apply]

end DataResCondition_2

open DataResCondition_2 in
theorem injInjective_2 : DataResCondition_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod π.1)) :=
    Ultralimits.PrimesMassTheory.injectiveGtZMod.comp hinj
  unfold evalIdentity_7
  rw [ResidueGeometry.singleLeSumZeroLeEq π.1 _ _ _ E' (fun v => onePointAlgebraicClosure (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), pairIdentity_8, E'.stepIdentityUnusedVariablesEq hoff]
  · simp [BinaryForms.Data.natDegreeNeEval, hred.1 v, C.existsIsUnitFactorial v, intMatrixCast, onePointAlgebraicClosure, homogeneousCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end
