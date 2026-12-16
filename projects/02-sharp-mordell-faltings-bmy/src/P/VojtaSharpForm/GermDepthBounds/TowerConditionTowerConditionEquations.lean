import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.VojtaSharpForm.GermDepthBounds.TowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm.TowerConditionTowerCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

theorem mvPolynomialIdentity_9 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
    (d : Derivation ℚ L L) (x : ι → L) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem aevalIdentity_385 {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    [DecidableEq ι] (z : Arithmetic.V.PointImpl K F) (D : Derivation ℚ K K) (c : ι → K) (hc : ∀ l, c l ∈ z.A)
    (hD : ∀ l, D (c l) ∈ z.A) (q : MvPolynomial ι ℤ) :
    z.val (D (aeval c q)) = ∑ l, z.val (D (c l)) * aeval (z.val ∘ c) (pderiv l q) := by
  have hp : ∀ l, aeval c (pderiv l q) ∈ z.A := fun l => (mvPolynomialIdentity_3 z c hc _).1
  rw [mvPolynomialIdentity_9, (algebraMapEqSum z _ _ fun l _ => z.A.mul_mem (hp l) (hD l)).2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [algebraMapInProof_2 z (hp l) (hD l), (mvPolynomialIdentity_3 z c hc _).2, mul_comm]

theorem wIdentity_25 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : TangentImpl ρ x v) (s : σ) (w : σ ⊕ ν → F) (hw : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (hρ : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) : w = v s := by
  obtain ⟨-, hdetImpl, hvImpl, shiftInProof_7⟩ := h
  have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))
      (fun j => w (.inr j) - v s (.inr j)) = 0 := by
    funext i
    have e1 := hρ i
    have e2 := shiftInProof_7 s i
    rw [Fintype.sum_sum_type] at e1 e2
    have e3Impl : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ i)) =
        ∑ t, v s (.inl t) * aeval x (pderiv (.inl t) (ρ i)) :=
      Finset.sum_congr rfl fun t _ => by rw [hw, hvImpl]
    have e4 : ∑ j, aeval x (pderiv (.inr j) (ρ i)) * (w (.inr j) - v s (.inr j)) =
        ∑ j, w (.inr j) * aeval x (pderiv (.inr j) (ρ i)) -
          ∑ j, v s (.inr j) * aeval x (pderiv (.inr j) (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [e4]
    linear_combination e1 - e2 - e3Impl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hu
  funext l
  cases l with
  | inl t => rw [hw, hvImpl]
  | inr j => exact sub_eq_zero.mp (congrFun h0 j)

def equations {π σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (i : σ ⊕ ν) :
    MvPolynomial (π ⊕ (σ ⊕ ν)) ℤ :=
  i.elim (fun _ => 0) fun l => rename Sum.inr (ρ l)

theorem renameEqAlgebraMap {π ι F : Type} [CommRing F] (p : π → F) (q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr q) = map (algebraMap ℤ F) q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem univGtEquations {π σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : TangentImpl ρ x v) (p : π → F) :
    AevalPderivCondition (Finset.univ.image Sum.inl) (fun i => subst p (equations ρ i)) x := by
  obtain ⟨hz, hdetImpl, -, -⟩ := h
  have hmem : ∀ t : σ, (Sum.inl t : σ ⊕ ν) ∈ Finset.univ.image Sum.inl := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hU : ∀ i, i ∉ Finset.univ.image (Sum.inl : σ → σ ⊕ ν) → ∃ l, i = .inr l := by
    rintro (t | l) hi
    · exact absurd (hmem t) hi
    · exact ⟨l, rfl⟩
  have he : ∀ l, subst p (equations (π := π) ρ (.inr l)) = map (algebraMap ℤ F) (ρ l) := fun l =>
    renameEqAlgebraMap p (ρ l)
  refine ⟨fun i hi => ?_, fun w hw hLe_83 => ?_⟩
  · obtain ⟨l, rfl⟩ := hU i hi
    show aeval x (subst p (equations ρ (.inr l))) = 0
    rw [he, aeval_map_algebraMap]
    exact hz l
  · have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) (fun j => w (.inr j)) = 0 := by
      funext l
      have e1 := hLe_83 (.inr l) (by simp)
      simp only [he, pderiv_map, aeval_map_algebraMap] at e1
      rw [Fintype.sum_sum_type] at e1
      have e2 : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ l)) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hw _ (hmem t), zero_mul]
      rw [e2, zero_add] at e1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← e1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hu
    funext k
    cases k with
    | inl t => exact hw _ (hmem t)
    | inr j => exact congrFun h0 j

theorem injectiveGtElim {σ ν : Type} (l : ν) :
    Function.Injective fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl := by
  rintro (_ | a) (_ | b) h <;> simp_all

theorem pderivEqRename_3 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) :
    pderiv (.inr l) (dualNumber_3 R l) = rename (fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) :=
  pderiv_rename (injectiveGtElim l) none (R l)

theorem pderivEqZero_19 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) {l k : ν} (h : k ≠ l) : pderiv (.inr k) (dualNumber_3 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hk
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
  cases o <;> simp_all

theorem tangentDualNumber {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hz : ∀ l, aeval x (dualNumber_3 R l) = 0)
    (hAevalGtElim_2 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0)
    (hvImpl : ∀ s t, v s (.inl t) = if s = t then 1 else 0)
    (aevalPderiv_4 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (dualNumber_3 R l)) = 0) : TangentImpl (dualNumber_3 R) x v := by
  refine ⟨hz, ?_, hvImpl, aevalPderiv_4⟩
  have hM : (Matrix.of fun l k => aeval x (pderiv (.inr k) (dualNumber_3 R l))) =
      Matrix.diagonal fun l => aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) := by
    ext l k
    rw [Matrix.of_apply]
    by_cases h : l = k
    · subst h
      rw [Matrix.diagonal_apply_eq, pderivEqRename_3, aeval_rename]
    · rw [Matrix.diagonal_apply_ne _ h, pderivEqZero_19 R (Ne.symm h), map_zero]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => hAevalGtElim_2 l

end Arithmetic.V.SharpForm.TowerConditionTowerCondition
