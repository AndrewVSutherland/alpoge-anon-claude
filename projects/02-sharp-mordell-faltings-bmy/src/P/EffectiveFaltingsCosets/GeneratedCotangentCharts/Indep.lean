module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.LogBound
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.EffectiveForm
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm OptionEquivRightApplyOptionEquivTheory

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev NumberFieldMvPolynomialRelationsData.indepInProof_4 (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) : FieldCharZeroCharZeroQuotData :=
  ⟨IsDomainHenselianLocalRingCondition.Z.K, IsDomainHenselianLocalRingCondition.T, fun t => IsDomainHenselianLocalRingCondition.w t, IsDomainHenselianLocalRingCondition.indep⟩

variable (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀)

include IsDomainHenselianLocalRingCondition in
theorem NumberFieldMvPolynomialRelationsData.valueNeZero_209 : z o ≠ 0 := by
  intro h0
  have h1 : IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.coordImpl o) = 1 := by rw [IsDomainHenselianLocalRingCondition.hCoordIdentity, IsDomainHenselianLocalRingCondition.oneIdentity_114]
  have h := IsDomainHenselianLocalRingCondition.spec (X (EffectiveFormCarrier.coordImpl o) - 1) (by simp [h1])
  simp [algebraMapAeval, idealEqZero, EffectiveFormCarrier.coordImpl, h0] at h

include IsDomainHenselianLocalRingCondition in
theorem NumberFieldMvPolynomialRelationsData.aevalNeZero_29 (hs : (specialise θ qs).IsHomogeneous e)
    (heightLeFinrank : aeval z (specialise θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (specialise θ qs) ≠ 0 := by
  have h := hs.mvPolynomialIdentity_19 (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero IsDomainHenselianLocalRingCondition.valueNeZero_209)) heightLeFinrank

theorem NumberFieldMvPolynomialRelationsData.valueNeZero_184 (hs : (specialise θ qs).IsHomogeneous e)
    (heightLeFinrank : aeval z (specialise θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b) ≠ 0 := by
  intro h0
  have h := IsDomainHenselianLocalRingCondition.spec (X (EffectiveFormCarrier.isClosedImmersionEqRange b)) (by simp [h0])
  simp only [aeval_X, algebraMapAeval, idealEqZero, EffectiveFormCarrier.isClosedImmersionEqRange, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact IsDomainHenselianLocalRingCondition.aevalNeZero_29 hs heightLeFinrank h
  · exact h.elim ((hB b).mp b.2) IsDomainHenselianLocalRingCondition.valueNeZero_209

theorem NumberFieldMvPolynomialRelationsData.algOfSizeIndep_4 (hframesInProof : SizeCalculus.ModelCondition G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded g q) (hg : g ≤ G IsDomainHenselianLocalRingCondition.m) :
    AlgOfSize (G^[2] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ q)) := by
  have hvImpl : ∀ o' : Option (Fin (r + 1)),
      AlgOfSize (G IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (o'.elim (IsDomainHenselianLocalRingCondition.w EffectiveFormCarrier.aevalIdentity_4) IsDomainHenselianLocalRingCondition.Z.ξ) := by
    rintro (_ | l)
    · exact IsDomainHenselianLocalRingCondition.size _
    · rw [Option.elim_some, ← IsDomainHenselianLocalRingCondition.hCoordIdentity]
      exact IsDomainHenselianLocalRingCondition.size _
  refine (hframesInProof.mvPolynomialDistinct IsDomainHenselianLocalRingCondition.indepInProof_4 _ _).1 _ _ hvImpl
    ⟨q, 1, Bounded.mono hg hq, boundedDegreeMvPolynomial_2 _, by simp, ?_⟩
  rw [map_one, one_mul, aevalIdentity_37, IsDomainHenselianLocalRingCondition.hAevalIdentityEqAlgebraMap]

theorem NumberFieldMvPolynomialRelationsData.indepGt_27 (hG : ValuationCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m) (i : Fin IsDomainHenselianLocalRingCondition.Z.n) :
    IsDomainHenselianLocalRingCondition.indepInProof_4.FamImpl (G IsDomainHenselianLocalRingCondition.m) fun t => IsDomainHenselianLocalRingCondition.Z.D i (IsDomainHenselianLocalRingCondition.indepInProof_4.y t) := by
  have hm : r + 1 ≤ G IsDomainHenselianLocalRingCondition.m := hr.trans (hG.valuationStrictBound_2 _).le
  have hT : Fintype.card IsDomainHenselianLocalRingCondition.T ≤ G IsDomainHenselianLocalRingCondition.m := (Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.cardLeR_2).trans hm
  refine ⟨hT, hT, fun t =>
    AlgOfSize.mono ((Nat.le_add_left 2 IsDomainHenselianLocalRingCondition.m).trans (hG.addBound_4 _))
      (algOfSize_18 _ ?_)⟩
  have h := IsDomainHenselianLocalRingCondition.dual i (IsDomainHenselianLocalRingCondition.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change IsDomainHenselianLocalRingCondition.Z.D i (IsDomainHenselianLocalRingCondition.w t) = 0 ∨ IsDomainHenselianLocalRingCondition.Z.D i (IsDomainHenselianLocalRingCondition.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem NumberFieldMvPolynomialRelationsData.algOfSizeIndep_3 (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    (i : Fin IsDomainHenselianLocalRingCondition.Z.n) (j : EffectiveFormCarrier r B) :
    AlgOfSize (G^[2] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (IsDomainHenselianLocalRingCondition.Z.D i (IsDomainHenselianLocalRingCondition.w j)) :=
  hframesInProof.tendstoBound IsDomainHenselianLocalRingCondition.indepInProof_4 _ (IsDomainHenselianLocalRingCondition.Z.D i) _ (IsDomainHenselianLocalRingCondition.indepGt_27 hG hr i) (IsDomainHenselianLocalRingCondition.size j)

theorem NumberFieldMvPolynomialRelationsData.algOfSizeIndep_5 (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    {ω : MvPolynomialHomogeneousIsData_2 ρ} {g : ℕ} (hg : g ≤ G IsDomainHenselianLocalRingCondition.m)
    (hc : ∀ a b l, ∃ q, Bounded g q ∧ specialise θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin IsDomainHenselianLocalRingCondition.Z.n) : AlgOfSize (G^[3] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → IsDomainHenselianLocalRingCondition.Z.K :=
    Sum.elim (fun l => aeval IsDomainHenselianLocalRingCondition.Z.ξ (ω.c a IsDomainHenselianLocalRingCondition.Z.o l)) fun l => IsDomainHenselianLocalRingCondition.Z.D i (IsDomainHenselianLocalRingCondition.Z.ξ l)
  have hu : ∀ j, AlgOfSize (G^[2] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a IsDomainHenselianLocalRingCondition.Z.o l
      simpa [u, ← hq'] using IsDomainHenselianLocalRingCondition.algOfSizeIndep_4 hframesInProof hq hg
    · simpa [u, ← IsDomainHenselianLocalRingCondition.hCoordIdentity] using IsDomainHenselianLocalRingCondition.algOfSizeIndep_3 hG hframesInProof hr i (EffectiveFormCarrier.coordImpl l)
  have hb : r + 1 + 2 ≤ G^[2] IsDomainHenselianLocalRingCondition.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.addBound_4 _).trans (hG.powLeSize (i := 1) (by norm_num) le_rfl))
  refine (hframesInProof.mvPolynomialDistinct IsDomainHenselianLocalRingCondition.indepInProof_4 _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    Bounded.mono (by simpa using hb) (boundedDegreeMemMvPolynomial_2 Finset.univ _ _), boundedDegreeMvPolynomial_2 _,
    by simp, ?_⟩
  simp [u, effectiveForm_5, IsAlgClosedCharZeroCondition_2.natDegreeIdentity]

theorem NumberFieldMvPolynomialRelationsData.aevalIdentity_305 (b : B) (j : Fin IsDomainHenselianLocalRingCondition.Z.n) :
    IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b j =
      IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)) / IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b) := by
  have h : aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs) / IsDomainHenselianLocalRingCondition.Z.ξ b ^ e = IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b) := by
    rw [← IsDomainHenselianLocalRingCondition.powEqAeval_2 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (IsDomainHenselianLocalRingCondition.valueNeZero_65 b))]
  simp only [IsAlgClosedCharZeroCondition_2.updateRowInProof_2, h, Pi.smul_apply, smul_eq_mul, IsAlgClosedCharZeroCondition_2.evalLeUniv]
  rw [inv_mul_eq_div]

open Classical in
theorem NumberFieldMvPolynomialRelationsData.algOfSizeIndep (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    {ω : MvPolynomialHomogeneousIsData_2 ρ} {g : ℕ} (hg : g ≤ G IsDomainHenselianLocalRingCondition.m)
    (hc : ∀ a b l, ∃ q, Bounded g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : IsDomainHenselianLocalRingCondition.Z.K}
    (hf : f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b) :
    AlgOfSize (G^[4] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y f := by
  have hW := IsDomainHenselianLocalRingCondition.algOfSizeIndep_5 hG hframesInProof hr hg hc
  have hn : Fintype.card (Fin IsDomainHenselianLocalRingCondition.Z.n) ≤ G^[3] IsDomainHenselianLocalRingCondition.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.addBound_6).trans (hr.trans (hG.bLePow 3 _))
  have h1 : 1 ≤ G^[2] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hr.trans (hG.bLePow 2 _))
  have hdl : ∀ j, AlgOfSize (G^[3] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y
      (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b j) := by
    intro j
    rw [IsDomainHenselianLocalRingCondition.aevalIdentity_305 b j]
    exact algOfSizeAeval_2 hframesInProof _ h1 (IsDomainHenselianLocalRingCondition.algOfSizeIndep_3 hG hframesInProof hr j _)
      (AlgOfSize.mono (hG.powLeSize (i := 1) (by norm_num) le_rfl) (IsDomainHenselianLocalRingCondition.size _))
      (IsDomainHenselianLocalRingCondition.valueNeZero_184 hs heightLeFinrank hB b)
  rw [IsAlgClosedCharZeroCondition_2.univImage_3, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (hframesInProof.mvPolynomialDistinct _ _ (Fin IsDomainHenselianLocalRingCondition.Z.n)).2 _ hn fun i j => hW _ _
  · refine (hframesInProof.mvPolynomialDistinct _ _ (Fin IsDomainHenselianLocalRingCondition.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem NumberFieldMvPolynomialRelationsData.algOfSizeIndep_2 (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    {ω : MvPolynomialHomogeneousIsData_2 ρ} {g : ℕ} (hg : g ≤ G IsDomainHenselianLocalRingCondition.m)
    (hc : ∀ a b l, ∃ q, Bounded g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : IsDomainHenselianLocalRingCondition.Z.K}
    (hf₀ : f₀ ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)
    (rEqZero : f₀ ≠ 0) (I : Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) :
    AlgOfSize (G^[7] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y
      ((IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀) ^ (G^[6] IsDomainHenselianLocalRingCondition.m) / IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)) := by
  have h1 : 1 ≤ G^[4] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hr.trans (hG.bLePow 4 _))
  have hs0 := IsDomainHenselianLocalRingCondition.valueNeZero_184 hs heightLeFinrank hB b
  have hx : AlgOfSize (G^[5] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀) :=
    algOfSizeAeval_2 hframesInProof _ h1 (IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b hf₀) rEqZero
  have hPowEqLeTrans_6 : G^[5] IsDomainHenselianLocalRingCondition.m ≤ G^[6] IsDomainHenselianLocalRingCondition.m := hG.powLeSize (by norm_num) le_rfl
  have expInProof_148 : G IsDomainHenselianLocalRingCondition.m ≤ G^[6] IsDomainHenselianLocalRingCondition.m := hG.powLeSize (i := 1) (by norm_num) le_rfl
  refine (hframesInProof.mvPolynomialDistinct IsDomainHenselianLocalRingCondition.indepInProof_4 (G^[6] IsDomainHenselianLocalRingCondition.m) (Fin 2)).1
    ![IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀, IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)] _
    (fun j => by fin_cases j; exacts [AlgOfSize.mono hPowEqLeTrans_6 hx, AlgOfSize.mono expInProof_148 (IsDomainHenselianLocalRingCondition.size _)])
    ⟨X 0 ^ G^[6] IsDomainHenselianLocalRingCondition.m, X 1, boundedDegreeMvPolynomial_8 _ _,
      Bounded.mono (h1.trans (hG.powLeSize (by norm_num) le_rfl)) (boundedDegreeMvPolynomial _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
