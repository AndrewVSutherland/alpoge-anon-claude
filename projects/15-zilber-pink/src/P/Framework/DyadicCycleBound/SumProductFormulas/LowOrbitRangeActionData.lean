module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ArgsOps
public import P.Framework.DyadicCycleBound.EqualityGadgets.ScaleFlat
import P.Framework.DyadicCycleBound.SumProductFormulas.SubmoduleGtElim

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

def MatrixSubmoduleSubmoduleCondition {submoduleInProof_23 submoduleInProof_49 matrixSubmodule_2 Ls submoduleInProof_25 : Type} [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2] {l : ℕ}
    (E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3)
    (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (v : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  (∀ o, ∃! s : matrixSubmodule_2 × submoduleInProof_25, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : matrixSubmodule_2 × submoduleInProof_25, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : submoduleInProof_49 → submoduleInProof_6 l, adjoinEqTop (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (leCiSupBddAboveRangeLe j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def elimAlgebraMap_3 {submoduleInProof_23 submoduleInProof_49 matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F)
    (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F)
    (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (y : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × (inrInl ⊕ subgroupInProof ⊕ Unit))) : F :=
  y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => z.2.elim (algebraMapInProof ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (padicIntDistinct (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      adjoinEqTop (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def LowOrbitRangeActionData (P : FrameFrameNormData) (k σ₁ nR tNotMem G q₀ u : ℕ) (linearIndependentInProof : Bool → ℕ) {submoduleInProof_23 Ls submoduleInProof_25 : Type} [Fintype submoduleInProof_23]
    [Fintype submoduleInProof_25] {l : ℕ}
    (E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3) (f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  ∃ (R submoduleInProof_49 : Type) (_ : Fintype R) (_ : Fintype submoduleInProof_49) (lab : R → Option (ℕ × Bool))
      (V : (R → F) → (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3),
    DepSubmoduleSubgroupEquivDepData P k f lab V ∧ card R ≤ nR ∧ card submoduleInProof_49 ≤ nR ∧
    ∀ (factorialBound : Bool) (matrixSubmodule_2 inrInl subgroupInProof : Type) [Fintype matrixSubmodule_2] [Fintype inrInl] [Fintype subgroupInProof]
        (algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F))
      (padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)) (N q σ : ℕ), algebraMapInProof none = 0 → padicIntDistinct none = 0 → linearIndependentInProof factorialBound ≤ card matrixSubmodule_2
               → card matrixSubmodule_2 * u ≤ N →
      q₀ + card inrInl + card subgroupInProof + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (leCiSupBddAboveRangeLe : (R → F) → matrixSubmodule_2 → Ls → F) (tg : (R → F) → matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)),
        submoduleInProof_4 (N * q ^ 1020) (fun κ => elimAlgebraMap_3 algebraMapInProof padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) ∧
        (∀ κ, ValuationCondition σ₁ lab κ → G * #{s : matrixSubmodule_2 × submoduleInProof_25 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ tNotMem) ∧
        ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe κ) (tg κ) (V κ)

private def inrInlSubgroup {submoduleInProof_23 submoduleInProof_49 inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F)
    (o : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) : inrInl ⊕ subgroupInProof ⊕ Unit → F :=
  Sum.elim (algebraMapInProof (o.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjoinEqTop ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma algebraMapEqZero_13 {submoduleInProof_23 submoduleInProof_49 inrInl subgroupInProof : Type} {algebraMapInProof : Option submoduleInProof_23 → inrInl → F} {padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F}
    (hL : algebraMapInProof none = 0) (hw : padicIntDistinct none = 0) : inrInlSubgroup algebraMapInProof padicIntDistinct none = 0 := by
  funext z; rcases z with z | z | z <;> simp [inrInlSubgroup, hL, hw, valueEqZero_9]

private lemma algebraMapEqElim {submoduleInProof_23 submoduleInProof_49 matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F)
    (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F)
    (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) :
    elimAlgebraMap_3 algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg = fun y => y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => inrInlSubgroup algebraMapInProof padicIntDistinct (tg y.1 z.1) z.2 := rfl

private lemma submoduleMatrixSubmodule_4 {l a cardFactorial J M γ : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1))
    {cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C submoduleInProof_23 submoduleInProof_49 matrixSubmodule_2 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2]
    {st : X → Λ → Option (Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool))} {op : X → C → (Λ → submoduleInProof_6 l) → submoduleInProof_3}
        {v : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3}
    (h : ParDisjointSpanSpanData.MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.IsShiftedBaseInstance Λ (op v c))
        (hinImpl : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (eqnCutSubIff : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hvImpl : ∀ x, v x = ∑ y : submoduleInProof_49 → submoduleInProof_6 l, adjoinEqTop
             (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ParDisjointSpanSpanData.submoduleInProof_240 st op (Sum.elim x fun t => y t.1) v) :
    MatrixSubmoduleSubmoduleCondition (submoduleInProof_138 e cd J M γ) (ParDisjointSpanSpanData.elimCanonicalHeights (matrixSubmodule_2 := matrixSubmodule_2) e cd γ st op cl) (ParDisjointSpanSpanData.bindCanonicalHeights γ st op) v := by
  refine ⟨fun o => ParDisjointSpanSpanData.existsMatrixSubmodule h (hinImpl o), fun t => (eqnCutSubIff t).imp
    (fun h' b => ParDisjointSpanSpanData.existsMatrixSubmodule h (h' b)) fun h' b => (ParDisjointSpanSpanData.matrixSubmoduleIff h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [hvImpl, ParDisjointSpanSpanData.matrixSubmoduleIff h, ParDisjointSpanSpanData.matrixSubmoduleEqSubmodule e cd h hl hc h0 hγ hopImpl]

private lemma distBoundLeCard_3 {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C submoduleInProof_23 submoduleInProof_49 : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype submoduleInProof_23] {st : X → Λ → Option (Option (submoduleInProof_23 ⊕ submoduleInProof_49))} {op : X → C → (Λ → submoduleInProof_6 l) → submoduleInProof_3}
    (hX : 2 ^ I * card X ≤ a * n) (hinImpl : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + distBound_5 (ParDisjointSpanSpanData.arithmeticActionMatrixSubmodule st op v true)) + distBound_5 (ParDisjointSpanSpanData.arithmeticActionMatrixSubmodule st op v false)) ≤
      a * (I + 2) * n + γ * card submoduleInProof_23 := by
  have := ParDisjointSpanSpanData.cardBound_87 hinImpl
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ParDisjointSpanSpanData.distBoundEqAdd, ParDisjointSpanSpanData.distBoundIdentity_4, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem cardFactorialLinearIndependent {l a a' cardFactorial I n₀ k σ₁ J M γ : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} {P : FrameFrameNormData}
    (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a' + 1))
    {cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {submoduleInProof_23 : Type} [Fintype submoduleInProof_23]
    {f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3} (h : SubmoduleLabCondition 𝓜 P k σ₁ a I n₀ f) (hJImpl : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (linearIndependentInProof : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card submoduleInProof_23) ≤ linearIndependentInProof false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ linearIndependentInProof true * 2 ^ M) :
    LowOrbitRangeActionData P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + cardFactorial + (a' + 1) * (l + J)) (2 ^ M) linearIndependentInProof
      (submoduleInProof_138 e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, submoduleInProof_49, _, _, _, _, _, st, op, lab, V, hR, hcR, hExpIdentity_3, hX, hΛ, hC, hst, hopImpl, hop1Impl,
    hgd, hinImpl, eqnCutSubIff, hV⟩ := h
  refine ⟨R, submoduleInProof_49, inferInstance, inferInstance, lab, V, hR, hcR, hExpIdentity_3,
    fun factorialBound matrixSubmodule_2 inrInl subgroupInProof _ _ _ algebraMapInProof padicIntDistinct N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have hOneStrictBound_4 : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have hZImpl : 0 < 2 ^ (a * I) := by positivity
  have hCardEqCardSum_2 : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, hJImpl, pow_succ]; omega
  obtain ⟨cl, hclImpl⟩ := valueEqZero_140 (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, hJImpl, pow_succ]; omega)
  have hXN : card X ≤ card matrixSubmodule_2 * 2 ^ M := by
    cases factorialBound
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card submoduleInProof_23)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ParDisjointSpanSpanData.MatrixSubmoduleCondition_13 γ (st · · κ) (op · · κ) matrixSubmodule_2 J M := by
    refine fun κ hκ => ParDisjointSpanSpanData.matrixSubmodule_7 hγ h1 hCardEqCardSum_2 ?_
    cases factorialBound
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := distBoundLeCard_3 (st := (st · · κ)) (op := (op · · κ)) hG hX (hinImpl κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := ParDisjointSpanSpanData.distBoundLeCard_2 (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) hZImpl
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) hOneStrictBound_4, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => ParDisjointSpanSpanData.elimCanonicalHeights e cd γ (st · · κ) (op · · κ) cl,
    fun κ => ParDisjointSpanSpanData.bindCanonicalHeights γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => submoduleMatrixSubmodule_4 e hc h0 hγ (hpk κ hκ) hclImpl (hop1Impl · · κ) (hinImpl κ) (eqnCutSubIff κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have h6Impl : card (CoeffConstantZeroCondition cardFactorial l (a' + 1) J) + card (inrInl ⊕ subgroupInProof ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact ParDisjointSpanSpanData.submoduleGtElim_4 (q := q) e cd hst hopImpl hJImpl hΛ hC cl (algebraMapEqZero_13 hL hw) hγ h1 hN
      (hXN.trans hN) (by omega) h6Impl (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert ParDisjointSpanSpanData.matrixSubmoduleBound (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := submoduleInProof_23))

end
end ArithmeticProofFramework.DyadicCycleBound
