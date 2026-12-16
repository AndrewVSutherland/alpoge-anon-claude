import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.SumProd
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open scoped Classical

namespace ISupNonnegIdTheory
variable {P : Type} [CardNatAbsCondition P] {V : P → Type}

theorem ofFiniteGt (ha : PullAlgLamProjData) {I : P → Type} {F : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (hF : ProjectiveVarietiesCondition (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : ProjectiveVarietiesCondition V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := existsValuePos hF
  have hc : PowBoundAddBoundLamSqLeData (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine PowBoundAddBoundLamSqLeData.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (PowBoundAddBoundLamSqLeData.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (lamInProof_49 fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (PowBoundAddBoundLamSqLeData.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (lamInProof_49 fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := PowBoundAddBoundLamSqLeData.inlMemInr ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (lamInProof.matrixGt_2 .id')) hc
    fun _ => Finset.univ
  have hN' := PowBoundAddBoundLamSqLeData.submoduleEqTop ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := PowBoundAddBoundLamSqLeData.inlMemInr ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine singleIdentityEvalIdentity hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have condInr : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), condInr, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem ofFiniteSumProdGt (ha : PullAlgLamProjData) {I : P → Type} {F : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (hF : ProjectiveVarietiesCondition (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : ProjectiveVarietiesCondition V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := sumProd_2 ha hI hF fun _ => Finset.univ
  have hG : ProjectiveVarietiesCondition (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    sumProd_2 ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (lamInProof.matrixGt_2 .id'))
      (pullNeGt ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (lamInProof_49 fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := ofFiniteGt ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact mulDivMulRight (mulGt_27 ha hP (maxGt_6 ha hS)) fun π τ =>
    valuationIdentityEqAeval (F π τ) fun i => valueNonneg_137 hF ⟨π, i⟩ τ

theorem difPos (ha : PullAlgLamProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (p : P → Prop)
    (h₁ : ProjectiveVarietiesCondition (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : ProjectiveVarietiesCondition (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : ProjectiveVarietiesCondition V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := existsValuePos h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := existsValuePos h₂
  refine singleIdentityEvalIdentity (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (PowBoundAddBoundLamSqLeData.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (PowBoundAddBoundLamSqLeData.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end ISupNonnegIdTheory

open ISupNonnegIdTheory in
theorem pullAtom : ArithmeticEffectiveFormCondition_6 := by
  intro ha
  refine
    { pull := fun h t => pullNeGt ha h t
      atom := fun hf => singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha hf) (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha ha.zero) (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha ha.one) (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => mulGt_27 ha hf hg
      inv := fun hf => maxGt_6 ha hf
      pow := ?_
      max := fun hf hg => maxGt_5 ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine mulDivMulRight (sumProd_2 ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (FormsNcardCondition.fin hn)
      (pullNeGt ha hf (lamInProof.matrixGt_2 .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI hJImpl
    refine difPos ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine mulDivMulRight (hI _ Subtype.val (lamInProof.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine mulDivMulRight (hJImpl _ Subtype.val (lamInProof.val .id') fun π => Classical.choose (xEqInr _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (xEqInr _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (lamInProof.matrixGt_2 .id') Sigma.snd
    exact ⟨ofFiniteGt ha hI hF, ofFiniteSumProdGt ha hI hF, fun s => sumProd_2 ha hI hF s⟩

end Arithmetic.EffectiveFormImpl
