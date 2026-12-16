import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.ManySubmatrixManyFin

noncomputable section

namespace Arithmetic.EffectiveFormImpl.ManyAtomTheory

open Parshin Parshin.DataImpl ManyIdTheory
open Parshin.SpecialisationHeights (submatrixDet maxTop idealMembership_2)

variable {P : Type} [CardNatAbsCondition P] {V : P → Type} (al : PullAlgLamProjData) (finsuppAntidiagIffDegree : PullLamAtomProjData) (tr : PullLamLogProjData) (mm : MatrixLamCondition)
  {S : P → DepTauCardDepData}

theorem addIdentity_277 (T : DepTauCardDepData) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : lamInProof S)
include hS

theorem degreeEqValuation : lamInProof fun π => (S π).g := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_23 : lamInProof fun π => (S π).n₀ := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_24 : lamInProof fun π => (S π).n₁ := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem tA : lamInProof fun π => (S π).A := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem matrixGtEval : lamInProof fun π => (S π).m := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem existsSubalgebraIsAlgebraic : lamInProof fun π => (S π).s := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_3 : lamInProof fun π => (S π).r := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_4 : lamInProof fun π => (S π).M := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_25 : lamInProof fun π => (S π).M' := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega
theorem lamGt_27 : lamInProof fun π => (S π).M₁ := hS.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega

theorem lamGtDim_2 {w : P → ℕ} (hw : lamInProof w) : lamInProof fun π => dim (S π).g (w π) := ((lamInProof.const 2).mul hw).intermediateFieldGt.mul (degreeEqValuation hS).intermediateFieldGt
theorem lamGtAdd_2 : lamInProof fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((lamInProof.const 2).mul (lamGt_23 hS)).add (lamGt_24 hS)).intermediateFieldGt
theorem lamGtAdd_4 : lamInProof fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((lamInProof.const 2).mul (lamGt_23 hS)).add (lamGt_24 hS)).add (.const 1)

theorem finLamGtGt : FormsNcardCondition fun π => FlatComapBoundMemSpanData (S π) :=
  ((FormsNcardCondition.fin (lamGtDim_2 hS (lamGt_23 hS))).inlMemInr ((FormsNcardCondition.fin (lamGtDim_2 hS (lamGt_23 hS))).inlMemInr (FormsNcardCondition.fin (lamGtDim_2 hS (lamGt_24 hS))))).mprInProof
    (((FormsNcardCondition.fin (lamGtDim_2 hS (.const 2))).inlMemInr (FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_2 hS)))).mprInProof (FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_4 hS))))

theorem dimCarrierGt_2 : FormsNcardCondition fun π => DimCarrier (S π) :=
  (FormsNcardCondition.fin (lamGtDim_2 hS (.const 2))).mprInProof ((FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_2 hS))).inlMemInr
    (((FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_4 hS))).cardFunGt (finLamGtGt hS)).inlMemInr (FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_4 hS)))))

end

variable (z : ∀ π, MatrixDimDimData (V π) (S π)) (ν : P → ℕ)

include al

theorem algGt_6 (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, FlatComapBoundMemSpanData (S π)) :
    AlgImpl V fun π τ => ((z π).map τ.φ).rangeEqTop (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).rangeEqTop (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).rangeEqTop (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [MatrixDimDimData.rangeEqTop, MatrixDimDimData.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact algGt_3 al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem algGtMatrixDim (hS : lamInProof S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, DimCarrier (S π)) :
    AlgImpl V fun π τ => ((z π).map τ.φ).matrixDim_2 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).matrixDim_2 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [MatrixDimDimData.matrixDim_2, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact algGt_3 al _ al.one al.zero
  · exact al.det ((lamGtDim_2 hS (lamGtAdd_4 hS)).comp hρ) fun _ _ ρ' _ j => algGtUpdateCol al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).rangeEqTop (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (algGt_6 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem algGtCoord (hS : lamInProof S) (t : ∀ π, FlatComapBoundMemSpanData (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    AlgImpl V fun π τ => ((z π).map τ.φ).coordImpl (ν π) (t π) (j π) := by
  simp only [MatrixDimDimData.coordImpl]
  exact al.div (al.det (lamGtDim_2 hS (lamGtAdd_4 hS)) fun _ _ ρ _ l => algGtUpdateRow al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (algGt_6 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (lamGtDim_2 hS (lamGtAdd_4 hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include finsuppAntidiagIffDegree

theorem logBoundGt (m : P → ℕ → ℕ) (j : P → ℕ) (hm : lamInProof fun π => m π (j π)) (t : ∀ π, FlatComapBoundMemSpanData (S π)) :
    ProjectiveVarietiesCondition V fun π τ => ((z π).map τ.φ).logBound τ.v (m π) (j π) (t π) :=
  finsuppAntidiagIffDegree.elim (f := fun π τ t => ((z π).map τ.φ).logBound τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => finsuppAntidiagIffDegree.inv (finsuppAntidiagIffDegree.pow (finsuppAntidiagIffDegree.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    finsuppAntidiagIffDegree.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).logBound τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => finsuppAntidiagIffDegree.inv (finsuppAntidiagIffDegree.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => finsuppAntidiagIffDegree.zero

include tr in
theorem logMaxGt (hS : lamInProof S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : lamInProof c) (hm : ∀ π j, m π j ≤ c π) :
    EvenEvenData V fun π τ => ((z π).map τ.φ).maximalIdealIdentity τ.v (ν π) (m π) :=
  tr.log (finsuppAntidiagIffDegree.max finsuppAntidiagIffDegree.one (finsuppAntidiagIffDegree.many
    (I := fun π => FlatComapBoundMemSpanData (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).coordImpl (ν π) x.1 x.2) * ((z π).map τ.φ).logBound τ.v (m π) x.2.1 x.1)
    ((finLamGtGt hS).inlMemInr ((FormsNcardCondition.fin (lamGtDim_2 hS (lamGtAdd_4 hS))).subtypeValInjectiveGt _)) fun _ _ ρ hρ x => finsuppAntidiagIffDegree.mul
      (finsuppAntidiagIffDegree.atom (algGtCoord al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (logBoundGt al finsuppAntidiagIffDegree (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).lamInProof_2 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem dimCarrierGt (hS : lamInProof S) (t : ∀ π, DimCarrier (S π)) : ProjectiveVarietiesCondition V fun π τ => ((z π).map τ.φ).dimCarrier τ.v (ν π) (t π) :=
  finsuppAntidiagIffDegree.elim (f := fun π τ t => ((z π).map τ.φ).dimCarrier τ.v (ν π) t) t (fun _ _ _ _ _ => finsuppAntidiagIffDegree.one) fun _ _ ρ hρ _ =>
    finsuppAntidiagIffDegree.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).rangeEqTop (ν (ρ π))) (fun _ _ => 1)
      ((lamGtDim_2 hS (lamGtAdd_4 hS)).comp hρ) (finLamGtGt (hS.comp hρ)) (fun _ _ ρ' _ j =>
        algGt_6 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => finsuppAntidiagIffDegree.one).1

include tr

theorem aevalIdentityGt_7 (hS : lamInProof S) : EvenEvenData V fun π τ => ((z π).map τ.φ).aevalIdentity_4 τ.v (ν π) :=
  tr.log (finsuppAntidiagIffDegree.max finsuppAntidiagIffDegree.one (finsuppAntidiagIffDegree.many (f := fun π τ a => idealMembership_2 τ.v (((z π).map τ.φ).matrixDim_2 (ν π))
    (((z π).map τ.φ).dimCarrier τ.v (ν π)) (((z π).map τ.φ).p a)) (FormsNcardCondition.fin (lamGt_3 hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).matrixDim_2 (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).dimCarrier τ.v (ν (ρ π)))
        ((lamGtDim_2 hS (.const 2)).comp hρ) (dimCarrierGt_2 (hS.comp hρ))
        (fun _ _ ρ' hLamBound_4 j => algGtMatrixDim al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp hLamBound_4))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' hLamBound_4 j => dimCarrierGt al finsuppAntidiagIffDegree mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp hLamBound_4)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨FormsNcardCondition.fin ((lamGtDim_2 hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end Arithmetic.EffectiveFormImpl.ManyAtomTheory
