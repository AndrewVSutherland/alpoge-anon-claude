module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual

namespace PrimeCharPCondition_13

variable {F Φ Ω : Type} [Field F] [Algebra AlgebraicClosureCarrier F] [Field Φ] [Algebra AlgebraicClosureCarrier Φ] [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {g : ℕ}

theorem mulIdentity_68 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    natDegreeIdentity AlgebraicClosureCarrier (u * ψ) y = u • natDegreeIdentity AlgebraicClosureCarrier ψ y :=
  mul_smul _ _ _

theorem formNeZero (hB : CharZeroMatrixCondition) {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent AlgebraicClosureCarrier y) (hψ : ψ ≠ 0) : natDegreeIdentity AlgebraicClosureCarrier ψ y ≠ 0 := by
  rw [← mul_one ψ, mulIdentity_68]
  exact smul_ne_zero hψ ((hB AlgebraicClosureCarrier K n y).2.1.1 hy)

theorem algebraMapIdentity_11 (hM : CharZeroAlgebraMapCondition) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : natDegreeIdentity AlgebraicClosureCarrier ψ₁ y₁ = natDegreeIdentity AlgebraicClosureCarrier ψ₂ y₂) : natDegreeIdentity AlgebraicClosureCarrier (l ψ₁) (l ∘ y₁) = natDegreeIdentity AlgebraicClosureCarrier (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, natDegreeIdentity AlgebraicClosureCarrier ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change natDegreeIdentity AlgebraicClosureCarrier ψ₁ y₁ + natDegreeIdentity AlgebraicClosureCarrier (-ψ₂) y₂ = 0
    rw [h]
    unfold natDegreeIdentity
    rw [neg_smul, add_neg_cancel]
  have := (hM AlgebraicClosureCarrier Φ AlgebraicClosureCarrier Ω (RingHom.id AlgebraicClosureCarrier) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change natDegreeIdentity AlgebraicClosureCarrier (l ψ₁) (l ∘ y₁) + natDegreeIdentity AlgebraicClosureCarrier (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold natDegreeIdentity at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem algebraMapIdentity_545 (hM : CharZeroAlgebraMapCondition) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : AlgebraicClosureCarrier)
    (h : natDegreeIdentity AlgebraicClosureCarrier ψ₁ y₁ = natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier Φ c * ψ₂) y₂) :
    natDegreeIdentity AlgebraicClosureCarrier (l ψ₁) (l ∘ y₁) = algebraMap AlgebraicClosureCarrier Ω c • natDegreeIdentity AlgebraicClosureCarrier (l ψ₂) (l ∘ y₂) := by
  rw [algebraMapIdentity_11 hM l h, map_mul, AlgHom.commutes, mulIdentity_68]

theorem appendIdentity_6 (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) (a b : F →ₐ[AlgebraicClosureCarrier] Φ) (φ : F) (x : Fin g → F) :
    arithmeticAbelianHeights_29 (l.comp a) (l.comp b) φ x = natDegreeIdentity AlgebraicClosureCarrier (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def latticeInProof_2 (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem condEqAppend (a b : F →ₐ[AlgebraicClosureCarrier] Φ) (u v : Fin g → F) :
    (fun n => (cond (latticeInProof_2 g n).1 b a) (cond (latticeInProof_2 g n).1 v u (latticeInProof_2 g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [latticeInProof_2, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [latticeInProof_2, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem condEqAppend_2 (a b : F →ₐ[AlgebraicClosureCarrier] Φ) (x : Fin g → F) :
    (fun n => (cond (latticeInProof_2 g n).1 b a) (x (latticeInProof_2 g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [latticeInProof_2, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [latticeInProof_2, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem mapToLinearMap {a : F →ₐ[AlgebraicClosureCarrier] Φ} {b : F →ₐ[AlgebraicClosureCarrier] Φ} (ι : F →ₐ[AlgebraicClosureCarrier] F) (h : LetIToAlgebraCondition a b) :
    LetIToAlgebraCondition (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem linearIndependentGtAlgebraMap_2 {a b : F →ₐ[AlgebraicClosureCarrier] Φ} (h : LetIToAlgebraCondition a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent AlgebraicClosureCarrier y) :
    LinearIndependent (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have rEqZero := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (rEqZero i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem algebraicIndependentGtAlgebraMap (hPL : ArithmeticAbelianHeightsCondition_6) {a b : F →ₐ[AlgebraicClosureCarrier] Φ} (h : IsCompositumAlgebraMapCondition_2 a b) :
    LinearIndependentAdjoinCondition (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : LetIToAlgebraCondition a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : LetIToAlgebraCondition b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact linearIndependentGtAlgebraMap_2 hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact linearIndependentGtAlgebraMap_2 hd' hy

theorem intermediateFieldEqTop (hPL : ArithmeticAbelianHeightsCondition_6) {a b : F →ₐ[AlgebraicClosureCarrier] Φ} (h : IsCompositumAlgebraMapCondition_2 a b) :
    IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem appendInProof_5 (hb : RelIndexCondition_4) (ha : RelIndexCondition_3) (hPL : ArithmeticAbelianHeightsCondition_6) {a b : F →ₐ[AlgebraicClosureCarrier] Φ}
    (h : IsCompositumAlgebraMapCondition_2 a b) {φ : F} {x : Fin g → F} (hr : RelIndexCondition φ x) :
    RelIndexCondition (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : BijectiveOfRealCondition AlgebraicClosureCarrier (fun n => (cond (latticeInProof_2 g n).1 b a) (x (latticeInProof_2 g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (latticeInProof_2 g) (fun _ => φ) (fun _ => x)
      (algebraicIndependentGtAlgebraMap hPL h) (intermediateFieldEqTop hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : AlgebraicClosureCarrier →+* ℂ, (∀ _ : Bool, topFormModelCoeff σ φ x < ⊤) →
      topFormModelCoeff σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (latticeInProof_2 g n).1 b a) (x (latticeInProof_2 g n).2)) =
        ∏ _j : Bool, topFormModelCoeff σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (latticeInProof_2 g) (fun _ => φ) (fun _ => x)
      (algebraicIndependentGtAlgebraMap hPL h) (intermediateFieldEqTop hPL h) (fun _ => hx) (fun _ => hφ)
  rw [condEqAppend_2] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem condLatticeEq (hFPImpl : ArithmeticAbelianHeightsCondition_24) {φ : F} {x : Fin g → F} (hx : BijectiveOfRealCondition AlgebraicClosureCarrier x) (hφ : φ ≠ 0)
    {ι : F →ₐ[AlgebraicClosureCarrier] F} {k : F} (hk : natDegreeIdentity AlgebraicClosureCarrier (ι φ) (ι ∘ x) = natDegreeIdentity AlgebraicClosureCarrier k x) (α β : F →ₐ[AlgebraicClosureCarrier] Φ) :
    arithmeticAbelianHeights_29 α (β.comp ι) φ x = β (k / φ) • arithmeticAbelianHeights_29 α β φ x := by
  have hP : natDegreeIdentity AlgebraicClosureCarrier (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (latticeInProof_2 g n).1 β α) (x (latticeInProof_2 g n).2)) =
      natDegreeIdentity AlgebraicClosureCarrier (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (latticeInProof_2 g n).1 β α) (cond (latticeInProof_2 g n).1 (ι ∘ x) x (latticeInProof_2 g n).2)) :=
    hFPImpl Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (latticeInProof_2 g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [condEqAppend_2, condEqAppend] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change natDegreeIdentity AlgebraicClosureCarrier (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, arithmeticAbelianHeights_29, ← mulIdentity_68]
  congr 1
  ring

end PrimeCharPCondition_13

open PrimeCharPCondition_13 in
public theorem hprodAlgHom : ValuationConditionFilterCondition := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr hprodImpl hS
  have hx : BijectiveOfRealCondition AlgebraicClosureCarrier x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.dualInProof_6
  have hM := hF.dualInProof_13
  obtain ⟨τ, -, hμ, hAlgHomHprod⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id AlgebraicClosureCarrier F) hx hprodImpl
  rw [AlgHom.comp_id] at hAlgHomHprod
  generalize (τ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp i₁ = μ at hμ hAlgHomHprod
  have R₁ := appendInProof_5 hF.dualInProof_27 hF.dualInProof_39 hPL hprodImpl hr
  have R₂ := appendInProof_5 hF.dualInProof_27 hF.dualInProof_39 hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : natDegreeIdentity AlgebraicClosureCarrier (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := formNeZero hB R₁.1.1 R₁.2.1
  have hValueNonneg_66 : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), mulIdentity_68 (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have hEtaleCoordinatesBound : natDegreeIdentity AlgebraicClosureCarrier (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, mulIdentity_68 (algebraMap AlgebraicClosureCarrier Φ c₂), mulIdentity_68 (algebraMap AlgebraicClosureCarrier Φ (c₂ / c₁)), hc₁,
      mulIdentity_68 (algebraMap AlgebraicClosureCarrier Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ hValueNonneg_66]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (a b c : F →ₐ[AlgebraicClosureCarrier] Ω), LetIToAlgebraCondition a b →
      G.pt c = G.pt a + G.pt b → arithmeticAbelianHeights_29 c b φ x = algebraMap AlgebraicClosureCarrier Ω (c₂ / c₁) • arithmeticAbelianHeights_29 a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ hprodImpl hd
    have hclImpl : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, hAlgHomHprod, map_add])
    subst hclImpl
    rw [appendIdentity_6 l μ i₂ φ x, appendIdentity_6 l i₁ i₂ φ x]
    exact algebraMapIdentity_545 hM l _ hEtaleCoordinatesBound
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB AlgebraicClosureCarrier F g x).2.2 hx).1 (natDegreeIdentity AlgebraicClosureCarrier (ι φ) (ι ∘ x))
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), mulIdentity_68 (0 : F), zero_smul] at hk
    exact formNeZero hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have hExpEqBy_16 : LetIToAlgebraCondition μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : LetIToAlgebraCondition μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (mapToLinearMap ι (((hPL F F).2 Φ μ i₂).1 hExpEqBy_16))
  have hpt' : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [hAlgHomHprod, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id AlgebraicClosureCarrier F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' hpt'
  rw [condLatticeEq hF.dualInProof_32 hx hφ hk i₁ i₂, condLatticeEq hF.dualInProof_32 hx hφ hk μ i₂]
    at K
  have key₁ : arithmeticAbelianHeights_29 μ i₂ φ x = algebraMap AlgebraicClosureCarrier Φ (c₂ / c₁) • arithmeticAbelianHeights_29 i₁ i₂ φ x :=
    hEtaleCoordinatesBound.trans (mulIdentity_68 _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero hk0Impl hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap AlgebraicClosureCarrier Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap AlgebraicClosureCarrier Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show arithmeticAbelianHeights_29 c b φ x = arithmeticAbelianHeights_29 a b φ x ∨ arithmeticAbelianHeights_29 c b φ x = -arithmeticAbelianHeights_29 a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end Arithmetic.AbelianHeights.SmoothPlaces
