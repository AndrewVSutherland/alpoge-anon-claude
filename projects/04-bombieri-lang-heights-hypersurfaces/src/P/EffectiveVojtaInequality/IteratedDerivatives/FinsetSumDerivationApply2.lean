module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CommuteMvPolynomialCondition
open Matrix Module Arithmetic.V.UltrafilterLogDerivatives

theorem submatrixNeZero {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hspanImpl, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hspanImpl.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem finset_sum_derivation_apply {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def sumEqRange {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem sumIdentity_429 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    sumEqRange B v a x = ∑ c, B a c * v c x := by
  simp only [sumEqRange, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul]

theorem mulIdentity_598 {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    sumEqRange A (sumEqRange B v) = sumEqRange (A * B) v := by
  funext a
  simp only [sumEqRange, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem vIdentity_29 {r : ℕ} (v : Fin r → Derivation ℚ K K) : sumEqRange 1 v = v := by
  funext a
  simp [sumEqRange, Matrix.one_apply, ite_smul]

theorem submoduleBound_107 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (sumEqRange B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem submoduleIdentity_140 {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (sumEqRange B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (submoduleBound_107 B v) ?_
  have h := submoduleBound_107 A (sumEqRange B v)
  rwa [mulIdentity_598, hAB, vIdentity_29] at h

theorem addIdentity_1182 (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem submoduleMembership_74 {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (hvImpl : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [addIdentity_1182]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hvImpl a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CommuteMvPolynomialCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
open Matrix Module Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CommuteMvPolynomialCondition

theorem expansionVertical : LiftProCondition := by
  intro expansion 𝒮 X r v hvImpl
  classical
  obtain ⟨⟨hκ, hli⟩, hbrImpl⟩ := hvImpl
  have hSpanGtWithLp : DerivationCharZeroTheory.DetIdentityCondition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have hEval : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    have hkill : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [hEval]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis hSpanGtWithLp E hkill]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [hEval, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := submatrixNeZero M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have phiInProof_4 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [phiInProof_4, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := sumEqRange A⁻¹ v
  have hHX_3 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sumIdentity_429]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have hcoefImpl : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hHX_3, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hspanImpl : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    submoduleIdentity_140 A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have hzeroImpl : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (hcoefImpl β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hspanImpl ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, hspanImpl, fun a b => hzeroImpl _ ?_ fun d => ?_⟩
  · rw [sumIdentity_429]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← hcoefImpl g b, hg, Derivation.zero_apply]
  · rw [hspanImpl]
    exact submoduleMembership_74 v hbrImpl (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, hHX_3, hHX_3]
    split_ifs <;> simp

theorem hspanSubmodule_3 : DerivationSubmoduleCondition_2 := by
  intro 𝒮 X Φ r v v' μ hvImpl hspanImpl hEqInProof_42
  classical
  obtain ⟨e, he, hs⟩ := hEqInProof_42
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hspanImpl ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have hdetImpl : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 hvImpl.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have hmapImpl : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, hmapImpl]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 hdetImpl)
  · have hfunImpl : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.coeffIdentity_2 v' f) = fun f => e *ᵥ X.coeffIdentity_2 v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [FieldCharZeroCharZeroData.coeffIdentity_2, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, finset_sum_derivation_apply, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [hfunImpl]
    exact hs a

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
