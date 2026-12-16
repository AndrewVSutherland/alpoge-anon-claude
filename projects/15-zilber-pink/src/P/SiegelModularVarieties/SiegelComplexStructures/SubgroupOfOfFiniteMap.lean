import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section

namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem differentiableOnGtProd_2 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem differentiableOnGtDet {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiableOnGtProd_2 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem differentiableOnGtMul {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem differentiableOnGt_4 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((differentiableOnGtDet hM).inv hd).mul (differentiableOnGtDet fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem addGt_171 (P Q : Pt g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : TendstoFilterCondition)
include hL

private theorem arithmeticActionMembership (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  have hm : derivationInProof (δ * γ).1 = derivationInProof δ.1 * derivationInProof γ.1 := by
    simpa [derivationInProof] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem denNeZero_8 (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem denIdentity (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    den (δ * γ).1 τ = den δ.1 (arithmeticActionImpl γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def arithmeticActionDen_2 (k : ℕ) (h : Pt g → ℂ) (γ : submoduleAddSubmonoid g) (τ : Pt g) : ℂ :=
  h (arithmeticActionImpl γ.1 τ) / (den γ.1 τ).det ^ k

section subgroupOfInProof_3

variable (hL : TendstoFilterCondition) {k : ℕ} {h : Pt g → ℂ}
include hL

private theorem arithmeticActionEqDen_2 (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionDen_2 k h γ (arithmeticActionImpl δ.1 τ) = (den δ.1 τ).det ^ k * arithmeticActionDen_2 k h (γ * δ) τ := by
  have h₁ := denNeZero_8 hL δ hτ
  have h₂ := denNeZero_8 hL γ (arithmeticActionMembership hL δ hτ)
  rw [arithmeticActionDen_2, arithmeticActionDen_2, arithmeticActionIdentity hL γ δ hτ, denIdentity hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem mulIdentity_1083 {Γ' : Subgroup (submoduleAddSubmonoid g)} (hh : IsFormImpl Γ' k h) {η : submoduleAddSubmonoid g} (hη : η ∈ Γ')
    (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionDen_2 k h (η * γ) τ = arithmeticActionDen_2 k h γ τ := by
  have h₁ := denNeZero_8 hL γ hτ
  have h₂ := denNeZero_8 hL η (arithmeticActionMembership hL γ hτ)
  rw [arithmeticActionDen_2, arithmeticActionDen_2, arithmeticActionIdentity hL η γ hτ, hh.inv η hη _ (arithmeticActionMembership hL γ hτ), denIdentity hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem arithmeticActionIff_8 {γ : submoduleAddSubmonoid g} {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionDen_2 k h γ τ = 0 ↔ h (arithmeticActionImpl γ.1 τ) = 0 := by
  simp [arithmeticActionDen_2, denNeZero_8 hL γ hτ]

private theorem differentiableOnInProof_9 {Γ' : Subgroup (submoduleAddSubmonoid g)} (hh : IsFormImpl Γ' k h) (γ : submoduleAddSubmonoid g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => arithmeticActionDen_2 k h γ (of τ))
      {τ | of τ ∈ pNeEval g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ pNeEval g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => denNeZero_8 hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ pNeEval g} := fun i j => addGt_171 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => arithmeticActionImpl γ.1 (of τ) i j)
      {τ | of τ ∈ pNeEval g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOnGtMul (fun a b => addGt_171 _ _ _ a b)
      (differentiableOnGt_4 hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (arithmeticActionImpl γ.1 (of τ)))
      {τ | of τ ∈ pNeEval g} :=
    hh.holo.comp hact fun τ hτ => arithmeticActionMembership hL γ hτ
  have hpowImpl : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ pNeEval g} := (differentiableOnGtDet hden).pow k
  simp_rw [arithmeticActionDen_2, div_eq_mul_inv]
  exact hcomp.mul (hpowImpl.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem matrixLeDen {Γ' : Subgroup (submoduleAddSubmonoid g)} (hh : IsFormImpl Γ' k h) (γ γ₀ : submoduleAddSubmonoid g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ pNeEval g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖arithmeticActionDen_2 k h γ (arithmeticActionImpl γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [denIdentity hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, arithmeticActionIdentity hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (arithmeticActionImpl γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (denNeZero_8 hL γ (arithmeticActionMembership hL γ₀ hτ))) k
  rw [arithmeticActionDen_2, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end subgroupOfInProof_3

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open SiegelModularVarieties SiegelModularVarieties.QuotientGroupMkOutEqMulTheory Complex in
theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.subgroupOfOfFiniteMap : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.SubgroupFiniteIndexCondition := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → submoduleAddSubmonoid g := fun q => ((Quotient.out q : Γ) : submoduleAddSubmonoid g)⁻¹
  have key : ∀ (x : Γ) (τ : Pt g), τ ∈ pNeEval g →
      arithmeticActionDen_2 k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = arithmeticActionDen_2 k h (x : submoduleAddSubmonoid g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have existsCongr : ((η : Γ) : submoduleAddSubmonoid g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact mulIdentity_1083 hL hh existsCongr _ hτ
  refine ⟨fun τ => ∏ q, arithmeticActionDen_2 k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact differentiableOnGtProd_2 _ fun q _ => differentiableOnInProof_9 hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, arithmeticActionDen_2 k h (rep q) (arithmeticActionImpl δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * arithmeticActionDen_2 k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [arithmeticActionEqDen_2 hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, arithmeticActionDen_2 k h (rep q) τ := by
          have permInProof_11 : ∏ q, arithmeticActionDen_2 k h (rep (d⁻¹ • q)) τ = ∏ q, arithmeticActionDen_2 k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, permInProof_11]
  · intro γ₀ c hc
    choose C hC using fun q => matrixLeDen hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖arithmeticActionDen_2 k h (rep q) (arithmeticActionImpl γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (arithmeticActionIff_8 hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, arithmeticActionIff_8 hL hτ]
      simpa using h₀
