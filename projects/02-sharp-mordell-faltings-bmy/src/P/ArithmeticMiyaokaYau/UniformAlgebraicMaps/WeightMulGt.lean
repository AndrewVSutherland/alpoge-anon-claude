import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.AtomMany

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.DataImpl ManyIdTheory
open Parshin.SpecialisationHeights (submatrixDet maxTop idealMembership_2)

namespace ManyAtomTheory

section

variable {g J : ℕ} (κ : IntMetricSpaceMulActionDepClass g J)

theorem matrixPos_2 (j : ℕ) : 0 < κ.m j := by
  unfold IntMetricSpaceMulActionDepClass.m
  split_ifs <;> omega

theorem natAbsLeSubgroup (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold IntMetricSpaceMulActionDepClass.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem valueNonneg_365 : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold IntMetricSpaceMulActionDepClass.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem addIdentity_1030 : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold IntMetricSpaceMulActionDepClass.α
  push_cast
  field_simp

theorem mulLeDim : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := valueNonneg_365 κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast matrixPos_2 κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, IntMetricSpaceMulActionDepClass.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem factorialEqA_2 : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (matrixPos_2 κ i) (natAbsLeSubgroup κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (matrixPos_2 κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := addIdentity_1030 κ
  push_cast at h' ⊢
  rw [← h, ← h', IntMetricSpaceMulActionDepClass.z]
  ring

end

variable {P : Type} [CardNatAbsCondition P] {V : P → Type} (al : PullAlgLamProjData) (finsuppAntidiagIffDegree : PullLamAtomProjData) (tr : PullLamLogProjData) (mm : MatrixLamCondition) (weightInProof : LamCondition_11)
  {S : P → DepTauCardDepData}

include al mm weightInProof in
theorem finAtomGt {r s M w : P → ℕ} (hr : lamInProof r) (hs : lamInProof s) (hM : lamInProof M) (hw : lamInProof w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (ProjectiveVarietiesCondition V fun π τ => submatrixDet τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      ProjectiveVarietiesCondition V fun π τ => maxTop τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (FormsNcardCondition.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      weightInProof _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem mulGt_113 {f} {c : P → ℝ} (hf : EvenEvenData V f) (hc : lamInProof c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    EvenEvenData V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem mulGt_106 {f} (hS : lamInProof S) (hf : EvenEvenData V f) : EvenEvenData V fun π τ => (2 * (S π).g - 2) * f π τ :=
  mulGt_113 tr hf (((lamInProof.const 2).lamGtMul (degreeEqValuation hS).ofRealIdentity_3).lamGtSub (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, PowBoundAddBoundLamSqLeData (V π) (S π)) (hS : lamInProof S)

include al finsuppAntidiagIffDegree tr hS

theorem logManyGt {n : P → ℕ} (hn : lamInProof n) :
    EvenEvenData V fun π τ => valuationEqOne_2 τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (finsuppAntidiagIffDegree.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => mvPolynomialInProof_3 ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (FormsNcardCondition.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : lamInProof fun π => (q π : ℕ) := (hn.comp hρ).lamInProof_2 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := FormsNcardCondition.fin ((existsSubalgebraIsAlgebraic hS).comp hρ)
  refine (finsuppAntidiagIffDegree.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => mvPolynomialInProof_3 ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((FormsNcardCondition.fin hq).cardFunGt (FormsNcardCondition.fin ((lamGt_3 hS).comp hρ))).inlMemInr ((FormsNcardCondition.fin hq).cardFunGt (fs.inlMemInr fs)))
    fun _ _ ρ' hLamBound_4 σ => finsuppAntidiagIffDegree.atom (al.det (hq.comp hLamBound_4) fun _ _ matrixInProof_984 _ j => ?_)).1
  simp only [Matrix.of_apply, mvPolynomialInProof_3, PowBoundAddBoundLamSqLeData.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm weightInProof

theorem lamConstGt_3 {J : P → ℕ} (hJImpl : lamInProof J) (x : ∀ π, Fin (S π).g × IntMetricSpaceMulActionDepClass (S π).g (J π)) :
    EvenEvenData V fun π τ => ((z π).map τ.φ).maxAevalIdentity (J π) τ.v (x π) := by
  have h1 := logManyGt al finsuppAntidiagIffDegree tr z hS (lamInProof.const 1)
  have h2 := logManyGt al finsuppAntidiagIffDegree tr z hS (lamGt_3 hS)
  have LamAlgebraicNumbersCondition := hJImpl.add (lamInProof.const 1)
  have d {w : P → ℕ} (hw : lamInProof w) (A) :=
    (finAtomGt al mm weightInProof (lamGtDim_2 hS hw) (existsSubalgebraIsAlgebraic hS) (lamGt_4 hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := aevalIdentityGt_7 al finsuppAntidiagIffDegree tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : EvenEvenData V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (lamGt_23 hS) fun π => ((z π).c (x π).1).B)) (d (lamGt_24 hS) fun π => ((z π).c (x π).1).C))
      (d (lamGtAdd_2 hS) fun π => ((z π).c (x π).1).D)) (d (lamGtAdd_4 hS) fun π => ((z π).c (x π).1).E))
  have c3Impl : EvenEvenData V fun π τ => rankLeMinpoly τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (finsuppAntidiagIffDegree.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have ofNatCond := tr.smul (c := fun π => (x π).2.α) _ c3Impl ((lamInProof.const 1).lamInProof_28 fun π =>
    abs_le.2 ⟨by linarith [(valueNonneg_365 (x π).2).1], (valueNonneg_365 _).2⟩) LamAlgebraicNumbersCondition fun π => ⟨by omega, _, addIdentity_1030 _⟩
  have ofNatCond_2 := tr.smul (c := fun π => 3 * (x π).2.z) _ c3Impl
    (((lamInProof.const 3).mul (lamGtDim_2 hS (.const 2))).ofRealIdentity_3.lamInProof_28 fun π => mulLeDim _)
    ((LamAlgebraicNumbersCondition.pow (.const 2)).mul LamAlgebraicNumbersCondition.instFactorialMax) fun π => ⟨by positivity, factorialEqA_2 _⟩
  have dvdRflAlg := logMaxGt al finsuppAntidiagIffDegree tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) LamAlgebraicNumbersCondition
    fun π => natAbsLeSubgroup _
  exact tr.add (tr.add (mulGt_106 tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 ofNatCond)) h2) h1)) ofNatCond_2)
    (mulGt_113 tr (tr.add c2 dvdRflAlg) (tA hS).ofRealIdentity_3 fun π => ⟨(S π).A, by simp⟩)

theorem lamConstGt_2 {J : P → ℕ} (hJImpl : lamInProof J) : EvenEvenData V fun π τ => ((z π).map τ.φ).minInProof_6 (J π) τ.v :=
  have d := lamGtDim_2 hS (lamInProof.const 2)
  tr.min (mulGt_106 tr hS (logManyGt al finsuppAntidiagIffDegree tr z hS (lamGt_3 hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).maxAevalIdentity (J π) τ.v x)
      ((FormsNcardCondition.fin (degreeEqValuation hS)).inlMemInr ((FormsNcardCondition.fin (d.add (.const 1))).inlMemInr
        (((FormsNcardCondition.fin d).cardFunGt (FormsNcardCondition.fin (hJImpl.add (.const 1)))).inlMemInr (FormsNcardCondition.fin (hJImpl.add (.const 2))))))
      fun _ _ ρ hρ x => lamConstGt_3 al finsuppAntidiagIffDegree tr mm weightInProof (fun π => z (ρ π)) (hS.comp hρ) (hJImpl.comp hρ) x)

end ManyAtomTheory

open ManyAtomTheory in
theorem weightMulGt : LamConditionSubConditionCondition_2 := fun al finsuppAntidiagIffDegree tr mm weightInProof _ _ _ S z _ hS hJImpl =>
  tr.sub (tr.add
    (mulGt_113 tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (lamConstGt_2 al finsuppAntidiagIffDegree tr mm weightInProof z hS hJImpl)
      (((matrixGtEval hS).ofRealIdentity_3.lamGtMul ((matrixGtEval hS).ofRealIdentity_3.lamGtSub (.const 1))).lamGt_16 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (finAtomGt al mm weightInProof (lamGtDim_2 hS (matrixGtEval hS)) (existsSubalgebraIsAlgebraic hS) (lamGt_25 hS) (matrixGtEval hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).finiteIndexInProof).1))
    (tr.log (finAtomGt al mm weightInProof (degreeEqValuation hS) (existsSubalgebraIsAlgebraic hS) (lamGt_27 hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end Arithmetic.EffectiveFormImpl
