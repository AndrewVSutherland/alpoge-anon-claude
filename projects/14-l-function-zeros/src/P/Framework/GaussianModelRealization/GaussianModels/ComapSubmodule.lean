module

public import P.Framework.GaussianModelRealization.GaussianModels.CardEqLinearMap

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub PreorderSubMonotoneTagData

variable {C R : Type} {r r' : CardMonoCondition C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def ReadCondition (k₀ : Tag R) (W : SubReadSurjReadData ρ.M A B) (W' : SubReadSurjReadData ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem lowIdentity_4 (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [PreorderSubMonotoneTagData.low]

private theorem zIdentity_51 {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B) (hBA : B ≤ A)
    {Z : M.toSubmoduleSystem.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.relIdentity_15 ι _ _ (SubmoduleSystem.Sub.spanBound_2 hBA) le_rfl hB hA, W.hReadEqTop, h]
    exact W.N.rel_eq_zero_of_le le_rfl

variable {W : SubReadSurjReadData ρ.M A B} {W' : SubReadSurjReadData ρ'.M A' B'}

namespace ReadCondition

theorem relIdentity_11 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : ReadCondition k₀ W W' ι S S')
    (h₀ : ReadCondition k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.relIdentity_15 _ _ _ hB hA hC hD, W'.relIdentity_15 _ _ _ hB' hA' hC' hD',
    hX.idealIdentity_5 (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem submoduleEqTop {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') :
    ReadCondition k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.hTBound _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.hTBound _ _ _ hB' hA' hC' hD'⟩

theorem degreeOfLeN {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') :
    ReadCondition k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.readIdentity _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.readIdentity _ _ _ hB' hA' hC' hD'⟩
end ReadCondition

structure SrcSubMembershipConstSrcData (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace SrcSubMembershipConstSrcData
variable {c₀ : Tag C} (L : SrcSubMembershipConstSrcData c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : ReadCondition k₀ W W' ι S S') :
    ReadCondition k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [lowIdentity_4, lowIdentity_4, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((monoIdentity t hA).trans (arithmeticActionSumMemLe t A))
    (SubmoduleSystem.Sub.spanBound_2 L.le), W.matrixSub_6 t X hB hA⟩, le_sup_right,
    sup_le ((monoIdentity t hA').trans (arithmeticActionSumMemLe t A')) (SubmoduleSystem.Sub.spanBound_2 L.le'),
    W'.matrixSub_6 t X' hB' hA'⟩

theorem readCondition_9 : ReadCondition k₀ W W' Unit ⊤ ⊤ := by
  have e := SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [topIdentity_7, inf_top_eq, matrixIdentity_65, Function.comp_def, matrixIdentity_109, nIdentity,
    SubmoduleSystem.Sub.matrixEqS, lowIdentity_4] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.hReadEqTop Unit
  have h' := W'.hReadEqTop Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [nIdentity, L.le, L.le', le_rfl]

theorem numberFieldEqOne (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊥ ⊥ := by
  simpa only [matrixEqBot] using L.map (0 : Matrix ι Unit ℚ) L.readCondition_9

theorem readConditionSup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.numberFieldEqOne ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).submoduleEqTop ih

theorem detNeZero_2 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, ReadCondition k₀ W W' Unit (U i) (U' i)) : ReadCondition k₀ W W' μ (detNeZero_2 q U) (detNeZero_2 q U') :=
  L.readConditionSup _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [matrixIdentity_65, matrixIdentity_109, subEqTop_3] using L.detNeZero_2 (1 : Matrix ι ι ℚ) fun _ => L.readCondition_9

theorem comapSubmodule (t : Matrix κ ι ℚ) {T T'} (h : ReadCondition k₀ W W' κ T T') :
    ReadCondition k₀ W W' ι (T.comap t) (T'.comap t) := by
  obtain ⟨Z, Z', hZImpl, ⟨disjointSupport, hZord, dependsOnInProof_15⟩, hHZordTop_2, hHZordTop_3, hHZordTop⟩ := L.top ι
  obtain rfl := zIdentity_51 W L.le disjointSupport hZord dependsOnInProof_15
  obtain rfl := zIdentity_51 W' L.le' hHZordTop_2 hHZordTop_3 hHZordTop
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, hZImpl.comap t hY, ⟨le_inf disjointSupport (comapSubmoduleIff_3.1 ((arithmeticActionSumMemLe t B).trans hB)),
    inf_le_left, W.matrixSub_8 t Y hB hA⟩, le_inf hHZordTop_2 (comapSubmoduleIff_3.1
    ((arithmeticActionSumMemLe t B').trans hB')), inf_le_left, W'.matrixSub_8 t Y' hB' hA'⟩

theorem readConditionInf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).degreeOfLeN ih

theorem mvPolynomialIffEval (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, ReadCondition k₀ W W' Unit (K k) (K' k)) : ReadCondition k₀ W W' μ (mvPolynomialIffEval p K) (mvPolynomialIffEval p K') :=
  L.readConditionInf _ fun k => L.comapSubmodule _ (h k)

theorem singleIdentity_2 {S S' T T'} (hS : ReadCondition k₀ W W' ι S S') (hT : ReadCondition k₀ W W' κ T T') :
    ReadCondition k₀ W W' (ι × κ) (S.rectProd T) (S'.rectProd T') := by
  rw [singleIdentityIdentity_2, singleIdentityIdentity_2]
  exact (L.readConditionInf _ fun _ => L.comapSubmodule _ hS).degreeOfLeN (L.readConditionInf _ fun _ => L.comapSubmodule _ hT)

theorem relIdentity_11 {S S'} (h : ReadCondition k₀ W W' ι S S') : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank S' := by
  rw [FiniteMassSubmoduleSystem.rank, FiniteMassSubmoduleSystem.rank, ReadCondition.relIdentity_11 L.hN h (L.numberFieldEqOne ι)]

theorem logEqExp {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', ReadCondition k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : SubSumMatrixCases 𝒰 ι S) :
    ∃ S', ReadCondition k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = FlatRealization.detNeZero_2 q U') ∨ ∃ p, S' = FlatRealization.mvPolynomialIffEval p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := subEqBot_16 hS
  have toAddEquivInProof : ∀ k, ∃ U', ReadCondition k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.readCondition_9, ht⟩, ⟨⊥, by rw [h]; exact L.numberFieldEqOne Unit, hb⟩]
  choose U' hU' hQ using toAddEquivInProof
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.detNeZero_2 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.mvPolynomialIffEval p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end SrcSubMembershipConstSrcData

theorem leSupRightLeRflLe (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b ∧ ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := isGLBEqMul ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem SrcSubMembershipConstSrcData.aevalEqRange {γ : ℝ → C} {c : ℝ} (L : SrcSubMembershipConstSrcData ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    ReadCondition k₀ W W' Unit (W.read Unit (ρ.aevalEqRange k₀ γ c b)) (W'.read Unit (ρ'.aevalEqRange k₀ γ c b)) := by
  have h := leSupRightLeRflLe ρ k₀ γ c b
  have h' := leSupRightLeRflLe ρ' k₀ γ c b
  refine ⟨_, _, readGt ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [nIdentity, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end ArithmeticProofFramework.FlatRealization.TagReadTheory
