module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialLeCard

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

structure MvPolynomialMaxCardHspecData (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (maxInProof_17 w')^[Fintype.card ι] m₀
  powBoundInProof_64 : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : AevalPderivCondition T ρ x
  bounded : ∀ i ∉ T, Bounded m (ρ i)
  hExceptionalGt : ¬ Exceptional (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  hGenEqTop : gen w = ⊤
  spec : Specialises w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize (G m) (fun t : T => w t) (w i)

attribute [instance] MvPolynomialMaxCardHspecData.field MvPolynomialMaxCardHspecData.charZero

private theorem matrixNeZero_19 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : AevalPderivCondition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun hZInProof ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply hvImpl
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem hspecHlift {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.CharZeroMvPolynomialCondition_5) (hgen : Field.MvPolynomialSpecialisesCondition) (htan : Field.ArithmeticRelativeFormCondition_2)
    (hetale : SizeCalculus.CharZeroMvPolynomialCondition_2 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : AevalPderivCondition T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, Bounded m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (MvPolynomialMaxCardHspecData G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, hxTImpl, hb, edgeInProof_6, hex⟩ := mvPolynomialLeCard_2 hx hρ w'
  obtain ⟨K, _, _, w, hAevalIdentity_54, hspec, hrel, hind⟩ := hlift ι F T ρ x hxTImpl
  have hw : AevalPderivCondition T ρ w := hgen ι K F T ρ w x hspec hrel hxTImpl
  have weierstrassCurve_31 : id ≤ maxInProof_17 w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (maxInProof_17 w')^[j] m₀ := Function.id_le_iterate_of_id_le weierstrassCurve_31 j m₀
  have hInjectiveEqWeierstrassCurve_2 : (maxInProof_17 w')^[j] m₀ ≤ (maxInProof_17 w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le weierstrassCurve_31 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have hvalImpl (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have hMvPowerSeriesIdentity_3 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have hgen' : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact hAevalIdentity_54
  have hEvalIdentity_2 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [hvalImpl]; exact hrel i i.2
  have hdetImpl : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert matrixNeZero_19 hw using 3
    ext i j
    simp only [ρ', hMvPowerSeriesIdentity_3, hvalImpl]
    simp [e]
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨aevalEqPolynomial, hHgen_5⟩ := htan T {l // l ∉ T} K ρ' x' hgen' hEvalIdentity_2 hdetImpl linearIndependentInProof_55
  exact ⟨⟨T, ρ, (maxInProof_17 w')^[j] m₀, hInjectiveEqWeierstrassCurve_2, hm₀, hT, edgeInProof_6, hxTImpl, hb, hex, K, w, hAevalIdentity_54, hspec,
    hrel, hind, aevalEqPolynomial, hHgen_5.2.2.1, fun l => hetale _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
