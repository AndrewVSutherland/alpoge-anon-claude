module

public import P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure
public import P.Framework.SubmoduleSystems.L2Filtrations.CoeffCondition
public import P.Framework.SubmoduleSystems.L2Filtrations.DisjointUnion

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem degIdentity_13 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : L2Filtration L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDegree deg z = ∫ a, univFilter_25 (fun D => deg (F D)) f a := by
  have e : ∀ a, univFilter_25 (fun D => deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a => by simp only [univFilter_25, step, top]
  rw [L2Filtration.integratedDegree]
  exact (ioiEqIntegral ((integrableUnivFilter h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ fun a => (e a).symm))

section TendstoFinsetSumCondition
variable {x y : L2Filtration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def framePre (x y : L2Filtration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem stepLeFramePre {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ framePre x y β γ D :=
  Finset.le_sup (f := fun p => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem framePreIdentity_13 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    framePre x y β γ (D ∪ E) = framePre x y β γ D ⊔ framePre x y β γ E :=
  Finset.sup_union

theorem framePreIdentity_10 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    framePre x y β γ (D ∩ E) = framePre x y β γ D ⊓ framePre x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((supIdentity_5 (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq => ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact stepLeFramePre (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem framePreEqTop_2 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) : framePre x y β γ Finset.univ = ⊤ :=
  eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hx.top, hy.top])

theorem stepEqFramePre_4 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    x.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem stepEqFramePre_2 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    y.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

theorem stepEqFramePre_3 (fin : (range x.step).Finite) (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (c : ℝ) :
    (convolution x y).step c = framePre x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [stepIdentity_44 fin, hx.stepEqUniv]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact stepLeFramePre (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem framePreMemS {S : Sublattice L} (hx : CoeffCondition x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : framePre x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.numberFieldEqOne
  exact Finset.sup_mem (S : Set L) (ha ▸ hxS a) (fun _ h _ h' => S.sup_mem h h') D _
    fun p _ => S.inf_mem (hxS _) (hyS _)
end TendstoFinsetSumCondition

theorem degBoundInProof_2 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y) := by
  obtain ⟨n, β, hβ⟩ := strictMonoEqUniv hx
  obtain ⟨m, γ, hγ⟩ := strictMonoEqUniv hy
  have e0 : deg (framePre x y β γ ∅) = 0 := by simpa [framePre] using h0
  have top := framePreEqTop_2 hβ hγ
  rw [degIdentity_13 e0 top (stepEqFramePre_4 hβ hγ), degIdentity_13 e0 top (stepEqFramePre_2 hβ hγ),
    degIdentity_13 e0 top (stepEqFramePre_3 hx hβ hγ)]
  refine univFilterBound e0 (fun D E hD hE => ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [framePreIdentity_13, framePreIdentity_10 hβ hγ hD hE]
    exact sup _ (framePreMemS hβ hxS hyS D) _ (framePreMemS hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
