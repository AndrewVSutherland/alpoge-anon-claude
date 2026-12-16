import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin.SpecialisationHeights (submatrixDet maxTop idealMembership_2 top)

namespace ManyIdTheory

variable {P : Type} [CardNatAbsCondition P] {V : P → Type}

theorem algGt_3 (al : PullAlgLamProjData) {f g : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : AlgImpl V f) (hg : AlgImpl V g) : AlgImpl V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf lamInProof.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg lamInProof.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem algGtUpdateCol (al : PullAlgLamProjData) {r : P → ℕ} (M : ∀ π (τ : IsCompactContDiffCondition (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : IsCompactContDiffCondition (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : AlgImpl V fun π τ => M π τ (i π) (j π)) (hp : AlgImpl V fun π τ => p π τ (i π)) :
    AlgImpl V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact algGt_3 al _ hp hM

theorem algGtUpdateRow (al : PullAlgLamProjData) {r : P → ℕ} (M : ∀ π (τ : IsCompactContDiffCondition (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : IsCompactContDiffCondition (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : AlgImpl V fun π τ => M π τ (i π) (j π)) (hp : AlgImpl V fun π τ => p π τ (j π)) :
    AlgImpl V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact algGt_3 al _ hp hM

theorem manySubmatrix (al : PullAlgLamProjData) (finsuppAntidiagIffDegree : PullLamAtomProjData) : MatrixLamCondition := by
  intro P _ V J r A ω hr hJImpl hA hω
  have h1 : ProjectiveVarietiesCondition V fun π τ => submatrixDet τ.v (A π τ) (ω π τ) :=
    (finsuppAntidiagIffDegree.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((FormsNcardCondition.fin hr).cardFunGt hJImpl)
      fun _ _ ρ hρ σ => finsuppAntidiagIffDegree.mul
        (finsuppAntidiagIffDegree.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' hLamBound_4 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp hLamBound_4) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((finsuppAntidiagIffDegree.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (FormsNcardCondition.fin (hr.comp hρ)) fun _ _ ρ' hLamBound_4 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp hLamBound_4) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : ProjectiveVarietiesCondition V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (finsuppAntidiagIffDegree.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((FormsNcardCondition.fin hr).inlMemInr hJImpl) fun _ _ ρ hρ q => finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.pow (finsuppAntidiagIffDegree.max finsuppAntidiagIffDegree.one h2) hr) (finsuppAntidiagIffDegree.max finsuppAntidiagIffDegree.one (finsuppAntidiagIffDegree.inv h1)), fun p hp => ?_⟩
  simp only [idealMembership_2, div_eq_mul_inv]
  exact finsuppAntidiagIffDegree.mul (finsuppAntidiagIffDegree.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((FormsNcardCondition.fin hr).cardFunGt hJImpl).inlMemInr (FormsNcardCondition.fin hr))
      fun _ _ ρ hρ x => finsuppAntidiagIffDegree.mul
        (finsuppAntidiagIffDegree.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' hLamBound_4 j => algGtUpdateCol al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp hLamBound_4) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp hLamBound_4).lamGt_5 fun π => (j π).1))))
        ((finsuppAntidiagIffDegree.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (FormsNcardCondition.fin (hr.comp hρ)) fun _ _ ρ' hLamBound_4 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp hLamBound_4) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (finsuppAntidiagIffDegree.inv h1)

theorem manyFin (al : PullAlgLamProjData) (finsuppAntidiagIffDegree : PullLamAtomProjData) : LamCondition_11 := fun _ _ _ _ _ _ b ξ j hs hw =>
  finsuppAntidiagIffDegree.pow (finsuppAntidiagIffDegree.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (FormsNcardCondition.fin hs) fun _ _ ρ _ l =>
    finsuppAntidiagIffDegree.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end ManyIdTheory

theorem manySubmatrixManyFin : LamConditionSubConditionCondition := fun al finsuppAntidiagIffDegree => ⟨ManyIdTheory.manySubmatrix al finsuppAntidiagIffDegree, ManyIdTheory.manyFin al finsuppAntidiagIffDegree⟩

end Arithmetic.EffectiveFormImpl
