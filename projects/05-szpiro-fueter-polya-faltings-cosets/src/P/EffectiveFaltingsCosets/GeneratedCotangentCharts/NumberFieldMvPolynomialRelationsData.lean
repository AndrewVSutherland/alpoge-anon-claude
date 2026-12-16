module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Coord
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.FgTopIffEssFiniteType

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def algebraMapAeval {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    EffectiveFormCarrier r B → F :=
  idealEqZero (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (specialise θ qs))

structure NumberFieldMvPolynomialRelationsData (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : IsAlgClosedCharZeroCondition_2 k r
  valuationIdentityIdentity_15 : Z.o = o
  T : Finset (EffectiveFormCarrier r B)
  mvPolynomialInProof_19 : EffectiveFormCarrier r B → MvPolynomial (EffectiveFormCarrier r B) ℤ
  m : ℕ
  natAbsLeSubgroup : m ≤ (maxInProof_17 (effectiveForm_9 G))^[Fintype.card (EffectiveFormCarrier r B)] m₀
  powBoundInProof_64 : m₀ ≤ m
  hTSubsetUnivErase : T ⊆ univErase_3 o
  keep : ∀ i ∉ univErase_3 o, mvPolynomialInProof_19 i = mvPolynomialEmpty μ qs e o i
  etale : AevalPderivCondition T mvPolynomialInProof_19 (algebraMapAeval θ qs e z o)
  bounded : ∀ i ∉ T, Bounded m (mvPolynomialInProof_19 i)
  hExceptionalGt : ¬ Exceptional (effectiveForm_9 G m) fun t : T => algebraMapAeval (B := B) θ qs e z o t.1
  w : EffectiveFormCarrier r B → Z.K
  hCoordIdentity : ∀ l, w (EffectiveFormCarrier.coordImpl l) = Z.ξ l
  hAevalIdentityEqAlgebraMap : w EffectiveFormCarrier.aevalIdentity_4 = algebraMap k Z.K θ
  spec : Specialises w (algebraMapAeval θ qs e z o)
  rel : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.FormsNcardCondition (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : Arithmetic.V.PointImpl Z.K F,
      Z.PrimeDepCondition_6 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = algebraMapAeval θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀)

theorem NumberFieldMvPolynomialRelationsData.aevalEqZero_157 {i : EffectiveFormCarrier r B} (hi : i ∉ univErase_3 o) :
    aeval IsDomainHenselianLocalRingCondition.w (mvPolynomialEmpty μ qs e o i) = 0 := by
  rw [← IsDomainHenselianLocalRingCondition.keep i hi]
  exact IsDomainHenselianLocalRingCondition.rel i fun h => hi (IsDomainHenselianLocalRingCondition.hTSubsetUnivErase h)

theorem NumberFieldMvPolynomialRelationsData.mulIdentity_391 (l : Fin (r + 1)) (b : B) :
    IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) * IsDomainHenselianLocalRingCondition.Z.ξ b = IsDomainHenselianLocalRingCondition.Z.ξ l := by
  have h := IsDomainHenselianLocalRingCondition.aevalEqZero_157 (i := EffectiveFormCarrier.adjoinRootMaximalIdeal l b)
    (by simp [univErase_3, EffectiveFormCarrier.adjoinRootMaximalIdeal, EffectiveFormCarrier.coordImpl])
  simp only [mvPolynomialEmpty, EffectiveFormCarrier.adjoinRootMaximalIdeal, map_sub, map_mul, aeval_X] at h
  rw [← IsDomainHenselianLocalRingCondition.hCoordIdentity, ← IsDomainHenselianLocalRingCondition.hCoordIdentity]
  exact sub_eq_zero.mp h

theorem NumberFieldMvPolynomialRelationsData.shiftEqAdd (l : Fin (r + 1)) (b : B) :
    IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.shift l b) = 1 + IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) := by
  have h := IsDomainHenselianLocalRingCondition.aevalEqZero_157 (i := EffectiveFormCarrier.shift l b)
    (by simp [univErase_3, EffectiveFormCarrier.shift, EffectiveFormCarrier.coordImpl])
  simp only [mvPolynomialEmpty, EffectiveFormCarrier.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem NumberFieldMvPolynomialRelationsData.powEqAeval_2 (b : B) :
    IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b) * IsDomainHenselianLocalRingCondition.Z.ξ b ^ e = aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs) := by
  have h := IsDomainHenselianLocalRingCondition.aevalEqZero_157 (i := EffectiveFormCarrier.isClosedImmersionEqRange b)
    (by simp [univErase_3, EffectiveFormCarrier.isClosedImmersionEqRange, EffectiveFormCarrier.coordImpl])
  simp only [mvPolynomialEmpty, EffectiveFormCarrier.isClosedImmersionEqRange, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, aevalIdentity_147, IsDomainHenselianLocalRingCondition.hAevalIdentityEqAlgebraMap] at h
  simp only [IsDomainHenselianLocalRingCondition.hCoordIdentity] at h
  rw [aevalIdentity_37]
  exact h

theorem NumberFieldMvPolynomialRelationsData.oneIdentity_114 : IsDomainHenselianLocalRingCondition.Z.ξ o = 1 :=
  (congrArg IsDomainHenselianLocalRingCondition.Z.ξ IsDomainHenselianLocalRingCondition.valuationIdentityIdentity_15).symm.trans IsDomainHenselianLocalRingCondition.Z.one

theorem NumberFieldMvPolynomialRelationsData.valueNeZero_65 (b : B) : IsDomainHenselianLocalRingCondition.Z.ξ b ≠ 0 := by
  have h := IsDomainHenselianLocalRingCondition.mulIdentity_391 o b
  rw [IsDomainHenselianLocalRingCondition.oneIdentity_114] at h
  exact right_ne_zero_of_mul_eq_one h

theorem NumberFieldMvPolynomialRelationsData.cardLeR_2 : Fintype.card IsDomainHenselianLocalRingCondition.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card IsDomainHenselianLocalRingCondition.hTSubsetUnivErase).trans (Finset.card_image_le.trans ?_)
  simp

theorem NumberFieldMvPolynomialRelationsData.addBound_6 : IsDomainHenselianLocalRingCondition.Z.n ≤ r := by
  have h := Fintype.card_congr IsDomainHenselianLocalRingCondition.free
  rw [Fintype.card_fin] at h
  exact h ▸ IsDomainHenselianLocalRingCondition.cardLeR_2

end Relations

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
