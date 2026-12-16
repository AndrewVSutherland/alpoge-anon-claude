import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open scoped Classical

namespace CasesDiteEqRightOfEqFalseTheory
variable {P : Type} [CardNatAbsCondition P]

def etaleCoordinatesAckBound_3 {P' : Type} [CardNatAbsCondition P'] (V : P → Type) (ρ : P' → P) (h : lamInProof ρ) :
    Hom ((EtaleCoordinates.algebraMapIdentity P').ackBound fun π => V (ρ π)) ((EtaleCoordinates.algebraMapIdentity P).ackBound V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def etaleCoordinatesAckBound {Γ' : EtaleCoordinates} {V I : P → Type} (ρ : Hom Γ' ((EtaleCoordinates.algebraMapIdentity P).ackBound V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((EtaleCoordinates.algebraMapIdentity (Σ π, I π)).ackBound fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.powDvdIdeal.lamGt_5 j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} (h : AlgImpl V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    AlgImpl V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem algGt_4 {P' : Type} [CardNatAbsCondition P'] {V : P → Type} {φ : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} {ρ : P' → P} (h : AlgImpl V φ)
    (t : lamInProof ρ) : AlgImpl (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.matrixGtCoeff.pull (etaleCoordinatesAckBound_3 V ρ t)⟩

theorem xEqInr {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem lamGt_32 (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : lamInProof c₁) (t₂ : lamInProof c₂) :
    lamInProof fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} (p : P → Prop)
    (h₁ : AlgImpl (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : AlgImpl (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : AlgImpl V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.matrixGtCoeff
  obtain ⟨c₂, t₂, d₂⟩ := h₂.matrixGtCoeff
  refine ⟨_, lamGt_32 p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem etaleCoordinatesGt (hd : PureEtaleCoordinatesSubmoduleData) {V : P → Type} (a : ∀ π, V π) :
    SubmoduleAckBoundCondition ((EtaleCoordinates.algebraMapIdentity P).ackBound V) fun π x => x.2 (a π) :=
  (hd.var (Γ := EtaleCoordinates.algebraMapIdentity P) V).denumerableIdentity (Hom.reflImpl _) a

end CasesDiteEqRightOfEqFalseTheory

open CasesDiteEqRightOfEqFalseTheory in
theorem pullAlgGt : ArithmeticEffectiveFormCondition_8 := by
  intro hd ht
  refine
    { pull := fun h t => algGt_4 h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, etaleCoordinatesGt hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.matrixGtCoeff hg.matrixGtCoeff⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.matrixGtCoeff hg.matrixGtCoeff⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.matrixGtCoeff hg.matrixGtCoeff⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.matrixGtCoeff hg.matrixGtCoeff⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.matrixGtCoeff hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI hJImpl
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (lamInProof.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (hJImpl _ Subtype.val (lamInProof.val .id') fun π => Classical.choose (xEqInr _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (xEqInr _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.matrixGtCoeff hg.matrixGtCoeff
      exact submoduleInProof_43.congr (e := fun π x => funext_iff)
        (hd.encodeInProof hS.1 fun Γ' ρ j => ht.eq (hS.2.matrixGtCoeff.pull (etaleCoordinatesAckBound ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.matrixGtCoeff.pull (etaleCoordinatesAckBound ρ j)
      exact hS.1.2.lamInProof_2 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (lamInProof.matrixGt_2 .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (ComapDistinctCondition.intro fun Γ' ρ j => A.matrixGtCoeff.pull (etaleCoordinatesAckBound ρ j))

end Arithmetic.EffectiveFormImpl
