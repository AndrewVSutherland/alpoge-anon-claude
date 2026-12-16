import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.ManySubmatrixManyFin

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.DataImpl Parshin.SlopeInequality.MatrixAddRightEmbeddingData ManyIdTheory
open Parshin.SpecialisationHeights (submatrixDet)

namespace ManyUpdateColTheory

variable {P : Type} [CardNatAbsCondition P] {V : P → Type} (al : PullAlgLamProjData) (finsuppAntidiagIffDegree : PullLamAtomProjData) (mm : MatrixLamCondition) (weightInProof : LamCondition_11)
  {g r s M : P → ℕ}

theorem lamGtDim (hg : lamInProof g) (w : ℕ) : lamInProof fun π => dim (g π) w := (lamInProof.const _).mul hg.intermediateFieldGt

theorem finGt_4 (hr : lamInProof r) (hM : lamInProof M) : FormsNcardCondition fun π => AtTopCondition_4 (r π) (M π) :=
  ((FormsNcardCondition.fin hr).cardFunGt (FormsNcardCondition.fin hM)).inlMemInr (FormsNcardCondition.fin hr)

include al

theorem algGt_5 (hr : lamInProof r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, AtTopCondition_4 (r π) (M π))
    (j : ∀ π, Fin (M π)) : AlgImpl V fun π τ => fderivEqZero ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => algGtUpdateCol al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem algGtRow (hg : lamInProof g) (z : ∀ π, MatrixInProof (V π) (g π) (s π) (M π)) (t : ∀ π, ConstVarSaturationData (g π) (M π))
    (j : ∀ π, Fin (M π)) : AlgImpl V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := lamGtDim hg
  al.mul (al.sub
    (al.mul (algGt_5 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (algGt_5 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (algGt_5 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (algGt_5 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (algGt_5 al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include finsuppAntidiagIffDegree weightInProof

theorem manyFinGt (hr : lamInProof r) (hs : lamInProof s) (hM : lamInProof M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, AtTopCondition_4 (r π) (M π)) :
    ProjectiveVarietiesCondition V fun π τ => detNeAlgebraMap τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  finsuppAntidiagIffDegree.inv (finsuppAntidiagIffDegree.many (f := fun π τ j => τ.v (fderivEqZero ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (FormsNcardCondition.fin hM) fun _ _ ρ hρ j => finsuppAntidiagIffDegree.mul
      (finsuppAntidiagIffDegree.atom (algGt_5 al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (weightInProof _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem submoduleGt_116 (hg : lamInProof g) (hs : lamInProof s) (hM : lamInProof M) (z : ∀ π, MatrixInProof (V π) (g π) (s π) (M π))
    (t : ∀ π, ConstVarSaturationData (g π) (M π)) : ProjectiveVarietiesCondition V fun π τ => ((z π).map τ.φ).submoduleInProof_112 τ.v (t π) :=
  have h := lamGtDim hg
  finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.mul
    (manyFinGt al finsuppAntidiagIffDegree weightInProof (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (manyFinGt al finsuppAntidiagIffDegree weightInProof (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (manyFinGt al finsuppAntidiagIffDegree weightInProof (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al finsuppAntidiagIffDegree in
theorem finWeightGt (hr : lamInProof r) (hs : lamInProof s) (hM : lamInProof M) (z : ∀ π, MatrixInProof (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : IsCompactContDiffCondition (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : LamCondition_18 (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      AlgImpl (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    ProjectiveVarietiesCondition V fun π τ => submatrixDet τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (FormsNcardCondition.fin hM) hA fun _ _ ρ hρ j =>
    weightInProof _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem factorialBoundGt_5 (hg : lamInProof g) (hs : lamInProof s) (hM : lamInProof M) (z : ∀ π, MatrixInProof (V π) (g π) (s π) (M π)) :
    ProjectiveVarietiesCondition V fun π τ => ((z π).map τ.φ).factorialBound τ.v :=
  have h := lamGtDim hg
  (finsuppAntidiagIffDegree.many (I := fun π => Fin (dim (g π) 32) → ConstVarSaturationData (g π) (M π))
    (f := fun π τ a => submatrixDet τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).submoduleInProof_112 τ.v (a i))
    ((FormsNcardCondition.fin (h 32)).cardFunGt ((finGt_4 (h 7) hM).inlMemInr ((finGt_4 (h 7) hM).inlMemInr (finGt_4 (h 17) hM))))
    fun _ _ ρ hρ a => finsuppAntidiagIffDegree.mul
      (finWeightGt mm weightInProof ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' hLamBound_4 j =>
          algGtRow al (hg.comp (hρ.comp hLamBound_4)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((finsuppAntidiagIffDegree.many (f := fun π τ i => ((z (ρ π)).map τ.φ).submoduleInProof_112 τ.v (a π i)) (FormsNcardCondition.fin ((h 32).comp hρ))
        fun _ _ ρ' hLamBound_4 i => submoduleGt_116 al finsuppAntidiagIffDegree weightInProof (hg.comp (hρ.comp hLamBound_4)) (hs.comp (hρ.comp hLamBound_4)) (hM.comp (hρ.comp hLamBound_4))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end ManyUpdateColTheory

open ManyUpdateColTheory in
theorem weightNeg : LamConditionSubConditionCondition_3 := fun al finsuppAntidiagIffDegree tr mm weightInProof _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (finWeightGt mm weightInProof hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (finWeightGt mm weightInProof (lamGtDim hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (factorialBoundGt_5 al finsuppAntidiagIffDegree mm weightInProof hg hs hM z)))⟩

end Arithmetic.EffectiveFormImpl
