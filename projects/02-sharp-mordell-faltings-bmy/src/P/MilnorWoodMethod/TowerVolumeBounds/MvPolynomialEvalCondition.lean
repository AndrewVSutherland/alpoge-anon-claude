import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.Core.TopologicalSpaceCondition_3.TendstoFinsetProdContinuousWithinTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {x : X} {D : ℕ}

def MvPolynomialEvalCondition_32 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) (D : ℕ) (f : X → ℂ) (q : MvPolynomial (Fin n) ℂ) : Prop :=
  U.IsLocalRingMaximalIdealCondition (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x D

theorem addGt_56 {f g : X → ℂ} (hf : U.IsLocalRingMaximalIdealCondition f x D) (hg : U.IsLocalRingMaximalIdealCondition g x D) :
    U.IsLocalRingMaximalIdealCondition (fun z => f z + g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem subGt_12 {f g : X → ℂ} (hf : U.IsLocalRingMaximalIdealCondition f x D) (hg : U.IsLocalRingMaximalIdealCondition g x D) :
    U.IsLocalRingMaximalIdealCondition (fun z => f z - g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem andSelfMemNhdsWithin_2 {f g : X → ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z) (hf : U.IsLocalRingMaximalIdealCondition f x D) :
    U.IsLocalRingMaximalIdealCondition g x D := by
  obtain ⟨C, h⟩ := hf
  refine ⟨C, (h.and self_mem_nhdsWithin).mono fun z hz => ?_⟩
  rw [← hfg z hz.2]
  exact hz.1

theorem mulGt_98 {f g : X → ℂ} (hg : ContinuousWithinAt g U.Ω x) (hf : U.IsLocalRingMaximalIdealCondition f x D) :
    U.IsLocalRingMaximalIdealCondition (fun z => g z * f z) x D := by
  obtain ⟨C, h⟩ := hf
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ < ‖g x‖ + 1 := hg.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖g x‖ + 1) * C, (h.and hb).mono fun z hz => ?_⟩
  have h0 : 0 ≤ C * ‖U.p z - U.p x‖ ^ D := (norm_nonneg _).trans hz.1
  calc ‖g z * f z‖ = ‖g z‖ * ‖f z‖ := norm_mul _ _
    _ ≤ (‖g x‖ + 1) * (C * ‖U.p z - U.p x‖ ^ D) :=
        mul_le_mul hz.2.le hz.1 (norm_nonneg _) (by positivity)
    _ = (‖g x‖ + 1) * C * ‖U.p z - U.p x‖ ^ D := by ring

theorem continuousWithinAtContinuousWithin (hp : ContinuousWithinAt U.p U.Ω x) {f : X → ℂ} {d : ℕ} (hDBound : d ≤ D)
    (hf : U.IsLocalRingMaximalIdealCondition f x D) : U.IsLocalRingMaximalIdealCondition f x d := by
  obtain ⟨C, h⟩ := hf
  have hq : ContinuousWithinAt (fun z => U.p z - U.p x) U.Ω x := hp.sub continuousWithinAt_const
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖U.p z - U.p x‖ < 1 := by
    have := hq.norm.eventually (gt_mem_nhds (show ‖U.p x - U.p x‖ < 1 by simp))
    exact this
  refine ⟨max C 0, (h.and hb).mono fun z hz => ?_⟩
  calc ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ D := hz.1
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.2.le hDBound) (le_max_right _ _)

theorem continuousWithinAtGtMvPolynomial (hp : ContinuousWithinAt U.p U.Ω x) (q : MvPolynomial (Fin n) ℂ) :
    ContinuousWithinAt (fun z => MvPolynomial.eval (U.p z - U.p x) q) U.Ω x := by
  exact (MvPolynomial.continuous_eval q).continuousAt.comp_continuousWithinAt (hp.sub continuousWithinAt_const)

theorem continuousWithinAtGtProd {r : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (β : Fin r → ℕ) : ContinuousWithinAt (fun z => ∏ i, g i z ^ β i) U.Ω x := by
  exact tendsto_finsetProd _ fun i _ => (hg i).pow (β i)

theorem mvPolynomialGt_28 (q : MvPolynomial (Fin n) ℂ) :
    MvPolynomialEvalCondition_32 U x D (fun z => MvPolynomial.eval (U.p z - U.p x) q) q := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem arithmeticCore {f g : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z)
    (h : MvPolynomialEvalCondition_32 U x D f q) : MvPolynomialEvalCondition_32 U x D g q := by
  exact andSelfMemNhdsWithin_2 (fun z hz => by simp only [hfg z hz]) h

theorem eventuallyOfForallGt : MvPolynomialEvalCondition_32 U x D (fun _ => 0) 0 := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem addGt_70 {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ} (hf : MvPolynomialEvalCondition_32 U x D f q)
    (hg : MvPolynomialEvalCondition_32 U x D g r) : MvPolynomialEvalCondition_32 U x D (fun z => f z + g z) (q + r) := by
  refine andSelfMemNhdsWithin_2 (fun z _ => ?_) (addGt_56 hf hg)
  simp only [map_add]
  ring

theorem mulGt_52 (a : ℂ) {f : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (h : MvPolynomialEvalCondition_32 U x D f q) :
    MvPolynomialEvalCondition_32 U x D (fun z => a * f z) (a • q) := by
  refine andSelfMemNhdsWithin_2 (fun z _ => ?_) (mulGt_98 (g := fun _ => a) continuousWithinAt_const h)
  simp only [MvPolynomial.smul_eval]
  ring

theorem sumGt_34 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} {q : ι → MvPolynomial (Fin n) ℂ}
    (h : ∀ i ∈ s, MvPolynomialEvalCondition_32 U x D (f i) (q i)) : MvPolynomialEvalCondition_32 U x D (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (eventuallyOfForallGt : MvPolynomialEvalCondition_32 U x D (fun _ => 0) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact addGt_70 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mulGt_34 (hp : ContinuousWithinAt U.p U.Ω x) {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ}
    (hg : ContinuousWithinAt g U.Ω x) (hf : MvPolynomialEvalCondition_32 U x D f q) (hgr : MvPolynomialEvalCondition_32 U x D g r) :
    MvPolynomialEvalCondition_32 U x D (fun z => f z * g z) (q * r) := by
  have h₁ := mulGt_98 hg hf
  have h₂ := mulGt_98 (continuousWithinAtGtMvPolynomial hp q) hgr
  refine andSelfMemNhdsWithin_2 (fun z _ => ?_) (addGt_56 h₁ h₂)
  simp only [map_mul]
  ring

theorem prodGt_45 (hp : ContinuousWithinAt U.p U.Ω x) {r : ℕ} {g : Fin r → X → ℂ}
    {G : Fin r → MvPolynomial (Fin n) ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (hG : ∀ i, MvPolynomialEvalCondition_32 U x D (g i) (G i)) (β : Fin r → ℕ) :
    MvPolynomialEvalCondition_32 U x D (fun z => ∏ i, g i z ^ β i) (∏ i, G i ^ β i) := by
  classical
  have hpowImpl : ∀ i (k : ℕ), MvPolynomialEvalCondition_32 U x D (fun z => g i z ^ k) (G i ^ k) := by
    intro i k
    induction k with
    | zero => simpa using mvPolynomialGt_28 (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
    | succ k ih =>
      simpa only [pow_succ] using mulGt_34 hp (hg i) ih (hG i)
  suffices ∀ s : Finset (Fin r), MvPolynomialEvalCondition_32 U x D (fun z => ∏ i ∈ s, g i z ^ β i) (∏ i ∈ s, G i ^ β i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialGt_28 (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact mulGt_34 hp (tendsto_finsetProd _ fun i _ => (hg i).pow (β i)) (hpowImpl a (β a)) ih

end Arithmetic.MilnorWood.Core.TopologicalSpaceCondition_3.TendstoFinsetProdContinuousWithinTheory
