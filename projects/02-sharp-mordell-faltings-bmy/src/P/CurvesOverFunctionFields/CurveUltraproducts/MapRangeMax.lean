import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

namespace FalseImpIffSumSmulIndexTheory

open Module FunctionFieldCurves IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem valuationIdentityIffExp (P : PlaceImpl k F) : P.valuationIdentity 1 = 0 := by
  simpa using L.ratFunc k F P 1 one_ne_zero

theorem orderIdentity_3 (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.valuationIdentity (a ^ c) = c * P.valuationIdentity a := by
  induction c with
  | zero => simp [valuationIdentityIffExp L P]
  | succ c ih =>
    rw [pow_succ, L.unfoldVAdd k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem orderIdentity (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := L.unfoldVAdd k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp L P] at h
  omega

theorem valuationIdentityIdentity_134 (P : PlaceImpl k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.valuationIdentity (f / y ^ c) = P.valuationIdentity f - c * P.valuationIdentity y := by
  rw [div_eq_mul_inv, L.unfoldVAdd k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    orderIdentity L P (pow_ne_zero _ hy), orderIdentity_3 L P hy]
  ring

theorem valuationIdentityIdentity_4 {y : F} (hy : y ≠ 0) (P : PlaceImpl k F) : evalLePow k y P = P.valuationIdentity y := by
  have h : (Function.support fun P : PlaceImpl k F => P.valuationIdentity y).Finite := L.ratFunc_4 k F y hy
  unfold evalLePow EqnLocallyOpensToBaseData.wittVector_11
  simp only [h, ↓reduceDIte]
  rfl

omit L

def mapRangeMax (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : EqnLocallyOpensToBaseData k F :=
  (c : ℤ) • (evalLePow k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [IrreducibleSubmoduleCondition k F] in
theorem maxIdentity_48 (y : F) (c : ℕ) (P : PlaceImpl k F) :
    mapRangeMax k y c P = c * max 0 (-(evalLePow k y P)) := by
  simp [mapRangeMax]

omit [IrreducibleSubmoduleCondition k F] in
theorem mulIdentity_652 (y : F) (c : ℕ) : (mapRangeMax k y c).asIdealEqP = c * (evalLePow k y).sumMax := by
  unfold mapRangeMax EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem powMembership_64 {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ pImpl k (mapRangeMax k y c) ↔
    ∀ P : PlaceImpl k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.placeCondition k F]
  refine forall_congr' fun P => ?_
  rw [maxIdentity_48, valuationIdentityIdentity_4 L hy, L.placeCondition_2 k F P y, L.placeCondition_2 k F P f, L.placeCondition_2 k F P (f / y ^ c)]
  simp only [PlaceImpl.oneLeFinrank, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, valuationIdentityIdentity_134 L P hf hy]
  rcases le_or_gt 0 (P.valuationIdentity y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.valuationIdentity y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem finrankBound_126 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (pImpl k (mapRangeMax k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.sumMax k F y hy
  have h := L.finrankCondition k F (mapRangeMax k y c) (by rw [mulIdentity_652, hp]; positivity)
  rwa [mulIdentity_652, hp] at h

theorem finrankBound_121 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - genusImpl k F ≤ finrank k (pImpl k (mapRangeMax k y c)) := by
  obtain ⟨_, hp⟩ := L.sumMax k F y hy
  obtain ⟨D, hD⟩ := L.frameCondition k F y hy
  have h := L.saturationInProof k F ⟨y, D, hD⟩ (mapRangeMax k y c)
  rw [mulIdentity_652, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (pImpl k ((⟨y, D, hD⟩ : Frame k F).K - mapRangeMax k y c)) := by positivity
  linarith

omit L

theorem yNeAlgebraMap {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [IrreducibleSubmoduleCondition k F] in
theorem finiteDimensionalLeFinrank_2 {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section IsClosedIsOpenCondition

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem powMembership_53 [∀ i, Nonempty (PlaceImpl k (F i))] (hL : subfieldInProof_3 U φ Φ)
    (hQ : ∀ Q : ∀ i, PlaceImpl k (F i), LeadInlCarrier U Φ Q ∨ ∃ P : PlaceImpl k₀ F₀, IsHomogeneousTendstoCondition U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : PlaceImpl k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : PlaceImpl k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine filterUpwardsEpsilon U (fun i (Q : PlaceImpl k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.evalLePow f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end IsClosedIsOpenCondition

end FalseImpIffSumSmulIndexTheory

open Module FunctionFieldCurves IntermediateField Filter FalseImpIffSumSmulIndexTheory

theorem placeInfinite : GroundLiftCondition := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (PlaceImpl k (F i)) := fun i =>
    have := L.ratFunc_8 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.sumMax k₀ F₀ x hx
  have hupImpl := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.ratFunc_5 k₀ F₀ (mapRangeMax k₀ x (genusImpl k₀ F₀ + 1))
  let b := Module.finBasis k₀ (pImpl k₀ (mapRangeMax k₀ x (genusImpl k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (pImpl k₀ (mapRangeMax k₀ x (genusImpl k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hcondImpl := fun j => (powMembership_64 L hx0 _ (f j)).mp (b j).2
  have logHeightLeFinrank := eventually_all.mpr fun j => powMembership_53 U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (hcondImpl j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := finrankBound_121 L hx (genusImpl k₀ F₀ + 1)
  filter_upwards [hupImpl, logHeightLeFinrank, hind] with i h1 h2 h3
  have hy := yNeAlgebraMap _ h1
  refine ⟨hy, ?_⟩
  have hle := finiteDimensionalLeFinrank_2 _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := finrankBound_126 L hy (genusImpl k₀ F₀ + 1)
  have := L.ratFunc_5 k (F i) (mapRangeMax k (Φ i x) (genusImpl k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ pImpl k (mapRangeMax k (Φ i x) (genusImpl k₀ F₀ + 1)) := fun j =>
    (powMembership_64 L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : pImpl k (mapRangeMax k (Φ i x) (genusImpl k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (pImpl k₀ (mapRangeMax k₀ x (genusImpl k₀ F₀ + 1))) : ℤ) ≤
      finrank k (pImpl k (mapRangeMax k (Φ i x) (genusImpl k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ genusImpl k₀ F₀ := by positivity
  nlinarith

end Arithmetic.Parshin.UnivFilterCondition
