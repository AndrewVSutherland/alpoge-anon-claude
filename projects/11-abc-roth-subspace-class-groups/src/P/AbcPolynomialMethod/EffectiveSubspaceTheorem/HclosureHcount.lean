import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.NcardConditionCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem polynomialAeval {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def mvPolynomialInProof_400 (w : σ → ℤ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mvPolynomialIffIsWeighted {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvPolynomialInProof_400 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def elimInrDep_3 (p : ℕ) {ι : Type} {dep : ι → ℕ} : elimInr dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem arithmeticActionIdentity_76 (m N : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittVectorAevalIdentity p K m N subringMvPolynomial_2 = WittVectorDegrees.arithmeticActionImpl subringMvPolynomial_2 (aevalIdentity p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittVectorAevalIdentity, WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.map_apply, WittVectorDegrees.coeffEqSupport, algebraMap_eq]

private theorem mvPolynomialDep_2 (m N : ℕ) (l : Fin N) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_400 K (elimInrDep_3 p (dep := fun _ : Fin N => m + 1))) 1 m
        (aevalIdentity p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolynomialIffIsWeighted, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem coeffIsWeightedHomogeneous (m N : ℕ)
    (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : elimInr fun _ : Fin N => m + 1) :
    ((wittVectorAevalIdentity p K m N subringMvPolynomial_2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (elimInrDep_3 p) (elimInrDep_3 p v) := by
  have h := WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl (Φ := mvPolynomialInProof_400 K (elimInrDep_3 p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) subringMvPolynomial_2
    (fun l => mvPolynomialDep_2 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mvPolynomialIffIsWeighted, one_mul] at h
  rw [arithmeticActionIdentity_76]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def elimInrDep_10 : Fin N × Fin (m + 1) ≃ elimInr (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem explicitBoundsEq_6 (x : Fin N × Fin (m + 1)) : elimInrDep_10 x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def finsuppEquivFunOnFinite_20 : ProjectiveVarietiesCondition (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (elimInrDep_10 (k, j))
      invFun := fun α v => α (elimInrDep_10.symm v).1 (elimInrDep_10.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem finsuppEqInl {R : Type} [AddCommMonoid R] (w : elimInr (fun _ : Fin N => m + 1) → R)
    (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), finsuppEquivFunOnFinite_20 a k j • w (elimInrDep_10 (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), finsuppEquivFunOnFinite_20 a x.1 x.2 • w (elimInrDep_10 (x.1, x.2)) :=
        (Fintype.sum_equiv elimInrDep_10 _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => finsuppEquivFunOnFinite_20 a k j • w (elimInrDep_10 (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem finsuppEqSum_31 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    Finsupp.weight (elimInrDep_3 p) a = ((∑ k, explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a k) : ℕ) : ℤ) := by
  rw [finsuppEqInl]
  simp only [explicitBoundsRothTheorem_2, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [elimInrDep_3, explicitBoundsEq_6, mul_comm]

private theorem sumIdentity_836 (ω : Fin N → ℝ) (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    asIdealEqP p ω a = (∑ k, ω k * (explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, finsuppEqInl, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [explicitBoundsRothTheorem_2, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [natDegreeBound, explicitBoundsEq_6, nsmul_eq_mul, pow_succ]
  field_simp

private theorem powIdentity_1133 (i : Fin N) (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    asIdealEqP p (valuationLtOne_2 {i}) a = (explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a i) : ℝ) / (p : ℝ) ^ m := by
  rw [sumIdentity_836]
  congr 1
  simp [valuationLtOne_2]
end Count

theorem hclosureHcount : NcardConditionCondition_14 := by
  classical
  intro hclosureImpl p _ K _ _ N q b X m θ subringMvPolynomial_2 hN hb hX hm hθ
  obtain ⟨S, hS, hcountImpl⟩ := hclosureImpl p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) hcountImpl)
  have hfsImpl : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S ∧
      (explicitBoundsRothTheorem_2 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨matrixInProof_20, hMatrixBound_2, hMatrixIdentity_27⟩ : ∃ matrixInProof_20 : Finset (ProjectiveVarietiesCondition fun _ : Fin N => m + 1),
      (∀ a, a ∈ matrixInProof_20 ↔ ∑ k, explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a k) = S) ∧
      matrixInProof_20.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S} :=
    ⟨hfin.toFinset.map finsuppEquivFunOnFinite_20.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨subringInProof_5, hValuationIdentity_2, hSubring_14⟩ : ∃ subringInProof_5 : Fin N → Finset (ProjectiveVarietiesCondition fun _ : Fin N => m + 1),
      (∀ i a, a ∈ subringInProof_5 i ↔ ∑ k, explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a k) = S ∧
        (explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (subringInProof_5 i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S ∧
        (explicitBoundsRothTheorem_2 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (hfsImpl i).toFinset.map finsuppEquivFunOnFinite_20.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (hfsImpl i)]⟩
  have hlt : q * ∑ i, (subringInProof_5 i).card < matrixInProof_20.card := by
    rw [hMatrixIdentity_27]
    simp only [hSubring_14]
    exact hcountImpl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ matrixInProof_20} → K) →ₗ[K] idealMvPowerSeries K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ matrixInProof_20} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ subringInProof_5 x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N (subringMvPolynomial_2 j.1.1)) (Φ c)).coeff
        (j.2 : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : ProjectiveVarietiesCondition fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N (subringMvPolynomial_2 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have hJImpl : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ subringInProof_5 x.2}) = q * ∑ i, (subringInProof_5 i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ subringInProof_5 x.2}) → K) <
      Module.finrank K ({a // a ∈ matrixInProof_20} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hJImpl,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ matrixInProof_20 then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ matrixInProof_20 := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (elimInrDep_3 p) (S : ℤ) := fun a ha => by
    rw [finsuppEqSum_31, (hMatrixBound_2 a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine depIffSupport_2.2 fun a ha => ?_
    rw [sumIdentity_836]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (hMatrixBound_2 a).1 (hsupp a ha)]
  · refine depIffSupport_3.2 fun a ha => ?_
    have hQ := polynomialAeval (coeffIsWeightedHomogeneous m N (subringMvPolynomial_2 f)) hhom
    have hw : Finsupp.weight (elimInrDep_3 p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [finsuppEqSum_31, Nat.cast_inj] at hw
    by_contra hsmImpl
    have hlt' : (explicitBoundsRothTheorem_2 p (finsuppEquivFunOnFinite_20 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← powIdentity_1133 i a]
      exact not_le.1 hsmImpl
    have h0 := congrFun hc ⟨(f, i), ⟨a, (hValuationIdentity_2 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
