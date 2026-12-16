module
public import P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma flatGt {D i u m : ℕ} {p : AddMonoidAlgebraData} {X X' A : Type} [Fintype A] {f : X → submoduleInProof_3} {f' : X → A → submoduleInProof_3}
    {n : X → A → Bool → ℕ} (h : FilterExpCondition_2 D i p u m f f' n) (r : X' → X) :
    FilterExpCondition_2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma leTransAddLeAddLeft {p : AddMonoidAlgebraData} {h u u' σ : ℕ} (H : p.SignIdentityWittVectorCondition h u σ) (e : u' ≤ u) : p.SignIdentityWittVectorCondition h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma cardIdentity_53 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def FlatCondition {ValuationSubringValuationCondition A : Type} [Fintype ValuationSubringValuationCondition] (n : A → Bool → ℕ) (σ : ℕ) (a : ValuationSubringValuationCondition → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma frameInProof_57 {frameInProof : Frame} {h i c u m m' σ : ℕ} {p : AddMonoidAlgebraData} {Z AddSubgroupMatrixWIdentityData ValuationSubringValuationCondition X A₁ A₂ : Type} [Fintype Z] [Fintype AddSubgroupMatrixWIdentityData]
    [Fintype ValuationSubringValuationCondition] [Fintype A₁] [Fintype A₂] {f : X → submoduleInProof_3} {F₁ : X → A₁ → submoduleInProof_3} {G : X × A₁ → A₂ → submoduleInProof_3}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : FilterExpCondition_2 frameInProof.D i p u m f F₁ fun _ => n₁)
    (E₂ : FilterExpCondition_2 frameInProof.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : frameInProof.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card ValuationSubringValuationCondition * (m' + m + u * (p.m + 2)) + frameInProof.s ≤ h)
    (hp : p.SignIdentityWittVectorCondition h (card ValuationSubringValuationCondition * u) σ) (ρ : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData → ValuationSubringValuationCondition → X) :
    SubmoduleSpanCondition_3 frameInProof h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : ValuationSubringValuationCondition → A₁, ∑ y₂ : ValuationSubringValuationCondition → A₂,
      adjoinEqTop (FlatCondition n₁ σ y₁ ∧ FlatCondition n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.intermediateFieldGt le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.intermediateFieldGt (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (FilterExpCondition_2.inlMemInr fun t => flatGt E₁ fun q : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card ValuationSubringValuationCondition * m')]) hp
  have hn : ∀ q : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData, ∑ y₁ : ValuationSubringValuationCondition → A₁, idealEqLog frameInProof.D (adjoinEqTop (FlatCondition n₁ σ y₁) : submoduleInProof_3) ≤ 2 ^ (card ValuationSubringValuationCondition * m') := by
    intro q
    calc ∑ y₁ : ValuationSubringValuationCondition → A₁, idealEqLog frameInProof.D (adjoinEqTop (FlatCondition n₁ σ y₁) : submoduleInProof_3) ≤ ∑ frameFlatCondition : ValuationSubringValuationCondition → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => oneBound_3 _
      _ = card (ValuationSubringValuationCondition → A₁) := by simp
      _ ≤ 2 ^ (card ValuationSubringValuationCondition * m') := by
          rw [cardIdentity_53, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (FilterExpCondition_2.inlMemInr fun t => flatGt E₂ fun x : (Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData) × (ValuationSubringValuationCondition → A₁) => (ρ x.1 t, x.2 t)).comapAlgebraMap
    (fun _ y₁ => adjoinEqTop (FlatCondition n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold adjoinEqTop; split_ifs; exacts [by exact_mod_cast CoeffSupportCondition.natAbsMvPolynomial (1 : ℤ), CoeffSupportCondition.aevalIff]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [FlatCondition, ← mul_assoc, mulIdentity_11, and_comm]

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
