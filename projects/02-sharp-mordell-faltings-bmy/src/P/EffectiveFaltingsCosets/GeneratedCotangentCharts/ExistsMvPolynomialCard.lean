module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.EffectiveForm
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma mvPolynomialIdentity_178 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    mvPolynomialIdentity_9 (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem existsMvPolynomialCard {G : ℕ → ℕ} (hG : ValuationCondition G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : MvPolynomialHomogeneousIsData_2 ρ) (hdata : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : EffectiveFormCarrier r B ≃ σ ⊕ ν) (τ : Fin IsDomainHenselianLocalRingCondition.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ IsDomainHenselianLocalRingCondition.m ∧ (∀ i, Bounded IsDomainHenselianLocalRingCondition.m (ρ' i)) ∧ TangentImpl ρ' x' v' ∧
      (∀ i, x' (eq i) = algebraMapAeval θ qs e z o i) ∧ ¬ Exceptional (effectiveForm_9 G IsDomainHenselianLocalRingCondition.m) (x' ∘ Sum.inl) ∧
      ∀ φ : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F, (∀ i, IsDomainHenselianLocalRingCondition.w i ∈ φ.A ∧ φ.val (IsDomainHenselianLocalRingCondition.w i) = algebraMapAeval θ qs e z o i) →
        (∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ φ.A) → ∀ I : Fin IsDomainHenselianLocalRingCondition.Z.n → EffectiveFormCarrier r B,
          matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I = matrixDet_3 x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : EffectiveFormCarrier r B → F := algebraMapAeval θ qs e z o
  let σ := {c // c ∈ IsDomainHenselianLocalRingCondition.T}
  let ν := {c // c ∉ IsDomainHenselianLocalRingCondition.T}
  let eq : EffectiveFormCarrier r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ IsDomainHenselianLocalRingCondition.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (IsDomainHenselianLocalRingCondition.mvPolynomialInProof_19 i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have valuationAlgebraMap_8 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (IsDomainHenselianLocalRingCondition.mvPolynomialInProof_19 i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, valuationAlgebraMap_8]
  have hzeroImpl : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, valuationAlgebraMap_8]
    exact IsDomainHenselianLocalRingCondition.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := IsDomainHenselianLocalRingCondition.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have hdetImpl : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0Impl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hv0Impl (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun hZInProof i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : TangentImpl ρ' x' v' := by
    refine ⟨hzeroImpl, hdetImpl, fun s t => rfl, fun s i => ?_⟩
    have hAevalIdentity_6 : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetImpl]
    have aevalElim_16 := congrFun hAevalIdentity_6 i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at aevalElim_16
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, aevalElim_16]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    IsDomainHenselianLocalRingCondition.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (cardBound_100 hG hdata.addLeG).trans (hm₀.trans IsDomainHenselianLocalRingCondition.powBoundInProof_64)
  · exact fun i => (IsDomainHenselianLocalRingCondition.bounded i.1 i.2).rename _
  · exact IsDomainHenselianLocalRingCondition.hExceptionalGt
  intro φ hφ hD I
  have hHsmooth : ζ = fun c => φ.val (IsDomainHenselianLocalRingCondition.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (eq.symm l)))) = v' (IsDomainHenselianLocalRingCondition.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := IsDomainHenselianLocalRingCondition.dual j (IsDomainHenselianLocalRingCondition.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w t.1)) - (if IsDomainHenselianLocalRingCondition.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = IsDomainHenselianLocalRingCondition.free.symm t
      · subst hj
        simp [φ.valuationEqOne]
      · have hj' : IsDomainHenselianLocalRingCondition.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.valueEqZero_2]
    · have hw : ∀ c, IsDomainHenselianLocalRingCondition.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval IsDomainHenselianLocalRingCondition.w (pderiv c (IsDomainHenselianLocalRingCondition.mvPolynomialInProof_19 i.1)) ∈ φ.A := fun c =>
        (MatrixSpanCondition.mvPolynomialIdentity_3 φ IsDomainHenselianLocalRingCondition.w hw _).1
      have htermImpl : ∀ c, φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w c)) *
          aeval (fun c => φ.val (IsDomainHenselianLocalRingCondition.w c)) (pderiv c (IsDomainHenselianLocalRingCondition.mvPolynomialInProof_19 i.1)) =
          φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w c) * aeval IsDomainHenselianLocalRingCondition.w (pderiv c (IsDomainHenselianLocalRingCondition.mvPolynomialInProof_19 i.1))) := fun c => by
        rw [φ.algebraMapInProof_2 (hD j c) (hmem c), (MatrixSpanCondition.mvPolynomialIdentity_3 φ IsDomainHenselianLocalRingCondition.w hw _).2]
      have hfst : ∑ l, φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, hHsmooth, htermImpl]
        rw [← (MatrixSpanCondition.algebraMapEqSum φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← mvPolynomialIdentity_178, IsDomainHenselianLocalRingCondition.rel i.1 i.2, map_zero, φ.valueEqZero_2]
      rw [← htan.2.2.2 (IsDomainHenselianLocalRingCondition.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (IsDomainHenselianLocalRingCondition.free j) i,
        sub_self]
  rw [matrixLead, matrixDet_3, ← Matrix.det_submatrix_equiv_self IsDomainHenselianLocalRingCondition.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hvImpl := congrFun (hy (IsDomainHenselianLocalRingCondition.free.symm s)) (eq (I (IsDomainHenselianLocalRingCondition.free.symm t)))
  rw [Equiv.apply_symm_apply] at hvImpl
  rw [← hvImpl, hx', hHsmooth, Equiv.symm_apply_apply]

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
