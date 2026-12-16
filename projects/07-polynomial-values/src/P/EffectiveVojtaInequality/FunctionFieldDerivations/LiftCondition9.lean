module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData
open Fintype (card)

namespace LiftCondition_77

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

theorem isAlgebraicIntermediateField {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem isTranscendenceBasisInProof_3 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, AlgOfSize g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => isAlgebraicIntermediateField hy (hbs i)

theorem algOfSizeGtAlgebraMap_3 {G : ℕ → ℕ} (hD : SizeCalculus.InrInlCarrier G) (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : AlgOfSize g E.y t) (hbs : ∀ i, AlgOfSize g E.y (b i)) : AlgOfSize (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem submoduleEqLinearMap (X : FieldCharZeroCharZeroContractionData) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have hallImpl : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have hmapImpl : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [hmapImpl, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, hallImpl z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ hMulLeAdd using fun z : t => htsImpl z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← hMulLeAdd a, ← hMulLeAdd a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← hMulLeAdd (e.symm k)]

end LiftCondition_77

open LiftCondition_77 in
theorem liftCondition_10 : LiftCondition_77 := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS hDrestrict hbalanced x hx
  obtain ⟨phiInProof_4, -, integralNormalizationInProof, -, -, -, -, ofSymmApply, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have hValueNonneg_35 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := submoduleEqLinearMap X c hS.base
  have hcard := hS.card_le
  let E₀ : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := hValueNonneg_35 g
  have h₂ := hValueNonneg_35 (G g)
  have h₃ := hValueNonneg_35 (G (G g))
  have hbs : ∀ i, AlgOfSize g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, AlgOfSize (G g) y (y i) := fun i => (phiInProof_4 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, AlgOfSize (G g) y t → AlgOfSize (G (G g)) E₁.y t := fun t ht =>
    algOfSizeGtAlgebraMap_3 integralNormalizationInProof E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => algOfSize (by omega) (hbs i)
  have hDx : AlgOfSize (G (G (G g))) E₁.y (D x) := by
    refine ofSymmApply E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (algOfSize (by omega) hx))
    rintro (i | k)
    exacts [up _ (algOfSize (by omega) (hbalanced i)), up _ (algOfSize (by omega) (hDrestrict (j k)))]
  have hyBImpl : IsTranscendenceBasis ℚ y := isTranscendenceBasisInProof_3 hS.indep hb hbs
  have hback : AlgOfSize (G (G (G (G g)))) y (D x) :=
    algOfSizeGtAlgebraMap_3 integralNormalizationInProof E₁ hyBImpl (by omega) (by omega) hDx fun i => algOfSize (by omega) (up _ (hy i))
  refine algOfSize ?_ hback
  have hidImpl : id ≤ G := fun n => by have := hValueNonneg_35 n; simp only [id]; omega
  have hIdLeIterateOfIdLeIdentity := Function.id_le_iterate_of_id_le hidImpl 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at hIdLeIterateOfIdLeIdentity
  exact hIdLeIterateOfIdLeIdentity.trans (hG' g)

end Arithmetic.V.EffectiveForm.Field
