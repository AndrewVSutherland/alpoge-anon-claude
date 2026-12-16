import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ValuationIdentityEqAeval
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open scoped Classical

namespace ISupNonnegIdTheory
variable {P : Type} [CardNatAbsCondition P]

theorem lamInProof_49 {α β : Type} [CardNatAbsCondition α] [CardNatAbsCondition β] {f : α → β} (h : ∀ a, sz (f a) ≤ sz a) : lamInProof f :=
  lamInProof.id'.lamInProof_14 h

theorem cardCardCongrGt_2 (p : P → Prop) {A : {π // p π} → Type} (h : FormsNcardCondition A) : FormsNcardCondition fun π => Σ' h : p π, A ⟨π, h⟩ := by
  have := h.1
  obtain ⟨B, c, m, b⟩ := h.2
  refine ⟨fun π => inferInstance, ⟨B, c, m, fun π => ?_⟩⟩
  show Nat.card _ ≤ B (sz π)
  by_cases hp : p π
  · have e : Nat.card (Σ' h : p π, A ⟨π, h⟩) = Nat.card (A ⟨π, hp⟩) :=
      Nat.card_congr ⟨fun x => x.2, fun k => ⟨hp, k⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e]
    exact b ⟨π, hp⟩
  · have : IsEmpty (Σ' h : p π, A ⟨π, h⟩) := ⟨fun x => hp x.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem lamOfFiniteGt {I : P → Type} {K : (Σ π, I π) → Type} (hI : FormsNcardCondition I) (hK : FormsNcardCondition K) :
    FormsNcardCondition fun π => ∀ i, K ⟨π, i⟩ := by
  have := hI.1
  have := hK.1
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hK.2.iocLeB
  refine ⟨fun π => inferInstance, (algebraMapIdentity_3.pow hI.2).lamInProof_2 fun π => ?_⟩
  have := Fintype.ofFinite (I π)
  rw [Nat.card_pi]
  calc ∏ i, Nat.card (K ⟨π, i⟩) ≤ ∏ _i : I π, c π := Finset.prod_le_prod' fun i _ => hc π i
    _ = c π ^ Nat.card (I π) := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

def PowBoundAddBoundLamSqLeData (V : P → Type) (f : ∀ π, IsCompactContDiffCondition (V π) → ℝ) : Prop :=
  ∃ (K : P → Type) (S : ∀ π (τ : IsCompactContDiffCondition (V π)), K π → τ.k), AlgCondition V K S ∧ ∀ π τ, f π τ = ⨆ k, τ.v (S π τ k)

variable {V : P → Type}

theorem PowBoundAddBoundLamSqLeData.congr {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : PowBoundAddBoundLamSqLeData V f) (e : ∀ π τ, g π τ = f π τ) : PowBoundAddBoundLamSqLeData V g :=
  let ⟨K, S, hS, e'⟩ := h; ⟨K, S, hS, fun π τ => (e π τ).trans (e' π τ)⟩

theorem PowBoundAddBoundLamSqLeData.valueNonneg_3 {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : PowBoundAddBoundLamSqLeData V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨K, S, hS, e⟩ := h
  rw [e]
  exact Real.iSup_nonneg fun k => τ.v.nonneg _

theorem PowBoundAddBoundLamSqLeData.pull (ha : PullAlgLamProjData) {P' : Type} [CardNatAbsCondition P'] {ρ : P' → P} {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : PowBoundAddBoundLamSqLeData V f)
    (t : lamInProof ρ) : PowBoundAddBoundLamSqLeData (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => K (ρ π), fun π => S (ρ π), ⟨hS.1.comp t, ?_⟩, fun π => e (ρ π)⟩
  exact ha.pull hS.2 (ρ := fun q : (Σ π, K (ρ π)) => (⟨ρ q.1, q.2⟩ : Σ π, K π))
    ((t.comp (lamInProof.matrixGt_2 .id')).lamInProof_14 fun _ => le_rfl)

theorem PowBoundAddBoundLamSqLeData.vanishingIdealIff (ha : PullAlgLamProjData) {f : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} (h : AlgImpl V f) : PowBoundAddBoundLamSqLeData V fun π τ => τ.v (f π τ) :=
  ⟨fun _ => Unit, fun π τ (_ : Unit) => f π τ, ⟨FormsNcardCondition.const Unit, ha.pull h (lamInProof.matrixGt_2 .id')⟩, fun _ _ => ciSup_const.symm⟩

theorem PowBoundAddBoundLamSqLeData.mul (ha : PullAlgLamProjData) {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : PowBoundAddBoundLamSqLeData V f) (hg : PowBoundAddBoundLamSqLeData V g) :
    PowBoundAddBoundLamSqLeData V fun π τ => f π τ * g π τ := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π × L π, fun π τ q => S π τ q.1 * T π τ q.2, ⟨hS.1.inlMemInr hT.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.mul (ha.pull hS.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.1⟩ : Σ π, K π)) (lamInProof_49 fun _ => le_rfl))
      (ha.pull hT.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.2⟩ : Σ π, L π)) (lamInProof_49 fun _ => le_rfl))
  · have := hS.1.1 π
    have := hT.1.1 π
    dsimp only
    rw [e, e', ← supIdentity_4 _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    simp only [map_mul]

theorem PowBoundAddBoundLamSqLeData.max (ha : PullAlgLamProjData) {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : PowBoundAddBoundLamSqLeData V f) (hg : PowBoundAddBoundLamSqLeData V g) :
    PowBoundAddBoundLamSqLeData V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π ⊕ L π, fun π τ => Sum.elim (S π τ) (T π τ), ⟨hS.1.mprInProof hT.1, ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, K π ⊕ L π) => V q.1) (I := fun q => K q.1) (J := fun q => L q.1)
      (f := fun q τ x => Sum.elim (S q.1 τ) (T q.1 τ) x) (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, K π)) (t.lamInProof_14 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hT.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, L π)) (t.lamInProof_14 fun _ => le_rfl)
  · have := hS.1.1 π
    have := hT.1.1 π
    have h : ∀ x, τ.v (Sum.elim (S π τ) (T π τ) x) =
        Sum.elim (fun k => τ.v (S π τ k)) (fun l => τ.v (T π τ l)) x := fun x => by cases x <;> rfl
    dsimp only
    rw [iSup_congr h, elimEqMax _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _, e, e']

theorem PowBoundAddBoundLamSqLeData.submoduleEqTop (ha : PullAlgLamProjData) {I : P → Type} {F : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (h : PowBoundAddBoundLamSqLeData (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : PowBoundAddBoundLamSqLeData V fun π τ => ⨆ i, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => Σ i, K ⟨π, i⟩, fun π τ q => S ⟨π, q.1⟩ τ q.2,
    ⟨hI.matrixGt_2 (I := fun a j => K ⟨a, j⟩) hS.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.pull hS.2 (ρ := fun q : (Σ π, Σ i, K ⟨π, i⟩) => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p, K p))
      (lamInProof_49 fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    rw [powIdentityInlEq (fun i k => τ.v (S ⟨π, i⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact iSup_congr fun i => e ⟨π, i⟩ τ

theorem PowBoundAddBoundLamSqLeData.inlMemInr (ha : PullAlgLamProjData) {I : P → Type} {F : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (h : PowBoundAddBoundLamSqLeData (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    PowBoundAddBoundLamSqLeData V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  have hI' : FormsNcardCondition fun π => {i // i ∈ s π} := hI.subtypeValInjectiveGt fun π i => i ∈ s π
  have hK' : FormsNcardCondition fun p : (Σ π, {i // i ∈ s π}) => K ⟨p.1, p.2.1⟩ :=
    hS.1.comp ((lamInProof.matrixGt_2 .id').lamGt_5 fun p => p.2.1)
  refine ⟨fun π => ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩, fun π τ g => ∏ i, S ⟨π, i.1⟩ τ (g i),
    ⟨lamOfFiniteGt (K := fun p => K ⟨p.1, p.2.1⟩) hI' hK', ?_⟩, fun π τ => ?_⟩
  · refine ha.prod (V := fun q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩) => V q.1)
      (I := fun q => {i // i ∈ s q.1}) (S := fun q τ i => S ⟨q.1, i.1⟩ τ (q.2 i)) ⟨hI'.comp (lamInProof.matrixGt_2 .id'), ?_⟩
    exact ha.pull hS.2 (ρ := fun r : (Σ q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩), {i // i ∈ s q.1}) =>
      (⟨⟨r.1.1, r.2.1⟩, r.1.2 r.2⟩ : Σ p, K p)) (lamInProof_49 fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    simp only [map_prod]
    rw [prodIdentity_55 (fun (i : {i // i ∈ s π}) k => τ.v (S ⟨π, i.1⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact (Finset.prod_coe_sort (s π) (fun i => F π τ i)).symm.trans
      (Finset.prod_congr rfl fun i _ => e ⟨π, i.1⟩ τ)

theorem PowBoundAddBoundLamSqLeData.cases (ha : PullAlgLamProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (p : P → Prop)
    (h₁ : PowBoundAddBoundLamSqLeData (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : PowBoundAddBoundLamSqLeData (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : PowBoundAddBoundLamSqLeData V f := by
  obtain ⟨K₁, S₁, hS₁, e₁⟩ := h₁
  obtain ⟨K₂, S₂, hS₂, e₂⟩ := h₂
  refine ⟨fun π => (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩),
    fun π τ => Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2),
    ⟨(cardCardCongrGt_2 p hS₁.1).mprInProof (cardCardCongrGt_2 (fun π => ¬p π) hS₂.1), ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩)) => V q.1)
      (I := fun q => Σ' h : p q.1, K₁ ⟨q.1, h⟩) (J := fun q => Σ' h : ¬p q.1, K₂ ⟨q.1, h⟩)
      (f := fun q τ x => Sum.elim (fun x => S₁ ⟨q.1, x.1⟩ τ x.2) (fun x => S₂ ⟨q.1, x.1⟩ τ x.2) x)
      (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS₁.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₁ q)) (t.lamInProof_14 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hS₂.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₂ q)) (t.lamInProof_14 fun _ => le_rfl)
  · have := fun h => hS₁.1.1 ⟨π, h⟩
    have := fun h => hS₂.1.1 ⟨π, h⟩
    have hx : ∀ x, τ.v (Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2) x) =
        Sum.elim (fun x : (Σ' h : p π, K₁ ⟨π, h⟩) => τ.v (S₁ ⟨π, x.1⟩ τ x.2))
          (fun x : (Σ' h : ¬p π, K₂ ⟨π, h⟩) => τ.v (S₂ ⟨π, x.1⟩ τ x.2)) x := fun x => by cases x <;> rfl
    rw [iSup_congr hx, elimEqMax _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    by_cases hp : p π
    · rw [powIdentityInlEq_2 (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        valueEqZero_571 (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun h => h hp),
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₁ ⟨π, hp⟩ τ
    · rw [valueEqZero_571 (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) hp,
        powIdentityInlEq_2 (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        max_eq_right (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₂ ⟨π, hp⟩ τ

end ISupNonnegIdTheory
end Arithmetic.EffectiveFormImpl
