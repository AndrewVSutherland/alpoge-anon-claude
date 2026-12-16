module
public import P.ThetaIntegralModels.SiegelModularForms.HfFderiv
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

theorem subalgebraSubalgebraOpensMem {M : ℕ} {p : subalgebraOpens g → Prop}
    (root : p (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (subalgebraOpens g) q))
    (theta : ∀ c, p (expInProof_5 M c)) (gradient : ∀ E, p (subalgebraOpens_4 M E))
    (add : ∀ F G, F ∈ subalgebraSubalgebraOpens g M → G ∈ subalgebraSubalgebraOpens g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ subalgebraSubalgebraOpens g M → G ∈ subalgebraSubalgebraOpens g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ subalgebraSubalgebraOpens g M → p F → ∀ (f : Frame g M) (i : arithmeticAbelianHeights_4 g),
      p (subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F))) :
    ∀ F ∈ subalgebraSubalgebraOpens g M, p F := by
  let S : Subalgebra ℚ (subalgebraOpens g) :=
    { carrier := {F | F ∈ subalgebraSubalgebraOpens g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : subalgebraSubalgebraOpens g M ≤ S := by
    refine sInf_le ⟨⟨algebraMapMembership_5 M, root⟩, fun c => ⟨expMembership_3 M c, theta c⟩,
      fun E => ⟨subalgebraOpensMembership_2 M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨subalgebraOpensMembership_3 hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def SubalgebraOpensRangeCondition_2 (g M : ℕ) (F : subalgebraOpens g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → subalgebraOpens g),
    (∀ d, G d ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem dsimpZeroMem {M k : ℕ} {H : subalgebraOpens g} (hH : H ∈ subalgebraSubalgebraOpens g M)
    (hk : MatrixOpensCondition k H) : SubalgebraOpensRangeCondition_2 g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, subalgebraOpens_10 j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem zeroMemSubalgebraOpens (M : ℕ) : SubalgebraOpensRangeCondition_2 g M 0 :=
  dsimpZeroMem (zero_mem _) (subalgebraOpens_10 0)

private theorem rangeIdentity_201 (D E : ℕ) (G : ℕ → subalgebraOpens g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem submoduleNonneg_5 {M D : ℕ} {G : ℕ → subalgebraOpens g}
    (h : ∀ d, G d ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, subalgebraOpens_10 d⟩

private theorem SubalgebraOpensRangeCondition_2.add {M : ℕ} {F G : subalgebraOpens g} (hF : SubalgebraOpensRangeCondition_2 g M F) (hG : SubalgebraOpensRangeCondition_2 g M G) :
    SubalgebraOpensRangeCondition_2 g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (submoduleNonneg_5 hA d).1 (submoduleNonneg_5 hB d).1, (submoduleNonneg_5 hA d).2.add (submoduleNonneg_5 hB d).2⟩
  · rw [Finset.sum_add_distrib, rangeIdentity_201, add_comm D E, rangeIdentity_201]

private theorem sumMembership_78 {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → subalgebraOpens g)
    (h : ∀ i ∈ s, SubalgebraOpensRangeCondition_2 g M (f i)) : SubalgebraOpensRangeCondition_2 g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (SubalgebraOpensRangeCondition_2 g M) (fun _ _ => SubalgebraOpensRangeCondition_2.add) (zeroMemSubalgebraOpens M) h

private theorem subalgebraOpensIdentity_18 (v : arithmeticAbelianHeights_4 g → subalgebraOpens g) (i : arithmeticAbelianHeights_4 g)
    (F G : subalgebraOpens g) : subalgebraOpens_5 (Function.update v i (F + G)) =
      subalgebraOpens_5 (Function.update v i F) + subalgebraOpens_5 (Function.update v i G) := by
  have key : ∀ H : subalgebraOpens g, subalgebraInProof_12.matrixDependent (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : arithmeticAbelianHeights_4 g => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (v s))
        i (fun t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) H)).det := by
    intro H
    unfold subalgebraInProof_12.matrixDependent
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have mulLeAdd : (fun t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F + G)) =
      (fun t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F) +
        fun t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold subalgebraOpens_5
  rw [key, key, key, mulLeAdd, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem subalgebraOpensIdentity_19 (v : arithmeticAbelianHeights_4 g → subalgebraOpens g) (i : arithmeticAbelianHeights_4 g) {ι : Type*}
    (s : Finset ι) (A : ι → subalgebraOpens g) : subalgebraOpens_5 (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, subalgebraOpens_5 (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => subalgebraOpens_5 (Function.update v i F))
    (subalgebraOpensIdentity_18 v i)) A s

private theorem algebraMapSubalgebraOpens_6 (q : ℚ) : MatrixOpensCondition 0 (algebraMap ℚ (subalgebraOpens g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g)]
  exact algebraMapSubalgebraOpens_2 _

theorem subalgebraAlgebraMapMem (g M : ℕ) : SubalgebraOpensRangeCondition g M := by
  intro F hF
  refine subalgebraSubalgebraOpensMem (p := SubalgebraOpensRangeCondition_2 g M)
    (dsimpZeroMem (algebraMapMembership_5 M) (algebraMapSubalgebraOpens_2 _))
    (fun q => dsimpZeroMem (Subalgebra.algebraMap_mem _ q) (algebraMapSubalgebraOpens_6 q))
    (fun c => dsimpZeroMem (expMembership_3 M c) (expInProof_23 M c))
    (fun E => dsimpZeroMem (subalgebraOpensMembership_2 M E) (subalgebraOpens_16 M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact sumMembership_78 _ _ fun d _ => sumMembership_78 _ _ fun e _ =>
      dsimpZeroMem (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [subalgebraOpensIdentity_19]
    refine sumMembership_78 _ _ fun d _ => dsimpZeroMem (subalgebraOpensMembership_3 (hA d).1 f i)
      (subalgebraOpens_36 (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using expInProof_23 M (f s)

def submoduleSubalgebraOpens (g M d : ℕ) : Submodule ℂ (subalgebraOpens g) :=
  Submodule.span ℂ {F | F ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d F}

end Arithmetic.AbelianHeights
