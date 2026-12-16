module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

namespace LiftCondition_16

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem mulIdentity_82 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem subIdentity_269 (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem addIdentity_649 (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem submoduleSpanInProof_48 {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    ArithmeticCondition_18 (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [addIdentity_649]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [subIdentity_269]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem singleIdentity_43 {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩

variable (pderivGt : CharZeroGermCondition)
include pderivGt

theorem dIdentity_29 (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d, (pderivGt ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem topLeSubmodule_5 (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def basisDerivation_4 (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((pderivGt ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (topLeSubmodule_5 pderivGt 𝒢)

theorem finrankIdentity_140 (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (basisDerivation_4 pderivGt 𝒢), Fintype.card_fin]

omit pderivGt in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢')

omit pderivGt in
theorem liftEqAlgebraMap (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit pderivGt in
theorem liftEqZero (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, mulIdentity_82]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit pderivGt in
theorem liftInProof_36 (el : GermSizeCondition) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.CoeffEvalCondition X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.CoeffEvalCondition X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [liftEqAlgebraMap]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [liftEqZero ε d hl]
    exact SizedCommutatorApplyTheory.coeffConditionIdentity hX

theorem liftIdentity_39 (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem liftIdentity_31 (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine dIdentity_29 pderivGt 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, liftEqAlgebraMap]
  · rw [h₂ l hl, liftEqZero ε d hl]

theorem liftIdentity_37 {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (liftIdentity_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [liftEqAlgebraMap, map_sum]
  · simp [liftEqZero ε _ hl]

theorem liftIdentity_35 (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine liftIdentity_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, liftEqAlgebraMap, liftEqAlgebraMap, liftIdentity_39 pderivGt,
      liftIdentity_39 pderivGt, map_sub]
  · rw [Derivation.commutator_apply, liftEqZero ε _ hl, liftEqZero ε _ hl, map_zero, map_zero,
      sub_zero]

omit pderivGt in
theorem valueEqZero_1229 (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem liftEqZero_10 (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine dIdentity_29 pderivGt 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, valueEqZero_1229, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [liftEqAlgebraMap, (ε.deriv _).2 m hm, sub_zero]
  · rw [liftEqZero ε d hl, map_zero, sub_zero]

theorem valueEqZero_915 (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  dIdentity_29 pderivGt 𝒢' fun l => by
    rw [Derivation.commutator_apply, valueEqZero_1229, valueEqZero_1229, sub_zero, Derivation.zero_apply]

theorem liftIdentity_44 (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine liftIdentity_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end LiftCondition_16

open LiftCondition_16 in
theorem liftCondition_23 : LiftCondition_16 := by
  intro pderivGt el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, mapZeroMapPow, hSingleIdentity_30, hSingleIdentity_29⟩ := singleIdentity_43 ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => liftIdentity_39 pderivGt ε _ x,
    fun m => (ε.deriv x).2 _ (hSingleIdentity_30 m), fun i => liftIdentity_39 pderivGt ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (basisDerivation_4 pderivGt 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [finrankIdentity_140 pderivGt, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((topLeSubmodule_5 pderivGt 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [liftIdentity_44 pderivGt ε, ← hp, liftIdentity_37 pderivGt ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := hSingleIdentity_29 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [finrankIdentity_140 pderivGt]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact liftInProof_36 ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((pderivGt ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact liftInProof_36 ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine submoduleSpanInProof_48 v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [liftIdentity_35 pderivGt ε, ← hp, liftIdentity_37 pderivGt ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [liftEqZero_10 pderivGt ε _ (hSingleIdentity_30 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, liftEqZero_10 pderivGt ε _ (hSingleIdentity_30 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [valueEqZero_915 pderivGt]
      exact zero_mem _

end Arithmetic.V.SharpForm
