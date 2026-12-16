module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
open Polynomial
open scoped NNReal

variable (E : Type*) {N : Type*} [Field E] [Field N] [Algebra E N] (w : Valuation N ℝ≥0)

private theorem zIdentity_74 (σ : N ≃ₐ[E] N) (z : N) : σ (σ⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private theorem zIdentity_79 (σ : N ≃ₐ[E] N) (z : N) : σ⁻¹ (σ z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def mvPowerSeriesIdentity : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [← ha, zIdentity_74]

def valuationLtOne_11 : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | (∀ z, w (τ z) = w z) ∧ ∀ z, w z ≤ 1 → w (τ z - z) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [AlgEquiv.mul_apply, ha.1, hb.1], fun z hz => ?_⟩
    have hsum := w.map_add_lt (ha.2 (b z) ((hb.1 z).trans_le hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at hsum
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [← ha.1, zIdentity_74], fun z hz => ?_⟩
    rw [← ha.1 (a⁻¹ z - z), map_sub a, zIdentity_74, Valuation.map_sub_swap]
    exact ha.2 z hz

variable {E w}

theorem arithmeticAbelianHeightsLe : valuationLtOne_11 E w ≤ mvPowerSeriesIdentity E w := fun _ h => h.1

theorem mulMembership_81 {σ ι : N ≃ₐ[E] N} (hσ : σ ∈ mvPowerSeriesIdentity E w) (hι : ι ∈ valuationLtOne_11 E w) :
    σ⁻¹ * ι * σ ∈ valuationLtOne_11 E w := by
  have hD : σ⁻¹ * ι * σ ∈ mvPowerSeriesIdentity E w :=
    (mvPowerSeriesIdentity E w).mul_mem ((mvPowerSeriesIdentity E w).mul_mem ((mvPowerSeriesIdentity E w).inv_mem hσ) (arithmeticAbelianHeightsLe hι)) hσ
  have hinv : ∀ y, w (σ⁻¹ y) = w y := (mvPowerSeriesIdentity E w).inv_mem hσ
  refine ⟨hD, fun z hz => ?_⟩
  calc w ((σ⁻¹ * ι * σ) z - z) = w (σ⁻¹ (ι (σ z) - σ z)) := by
        rw [map_sub σ⁻¹, zIdentity_79]; rfl
    _ = w (ι (σ z) - σ z) := hinv _
    _ < 1 := hι.2 _ ((hσ z).trans_le hz)

theorem algEquivMulApplyMem {x : N} (hx : ∀ ι ∈ valuationLtOne_11 E w, ι x = x) {σ : N ≃ₐ[E] N}
    (hσ : σ ∈ mvPowerSeriesIdentity E w) : ∀ ι ∈ valuationLtOne_11 E w, ι (σ x) = σ x := by
  intro ι hι
  calc ι (σ x) = σ ((σ⁻¹ * ι * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, zIdentity_74]
    _ = σ x := by rw [hx _ (mulMembership_81 hσ hι)]

variable (E w)

abbrev subgroupOfInProof := ↥(mvPowerSeriesIdentity E w) ⧸ (valuationLtOne_11 E w).subgroupOf (mvPowerSeriesIdentity E w)

def quotientOutInProof_2 (q : subgroupOfInProof E w) : N ≃ₐ[E] N := (Quotient.out q : mvPowerSeriesIdentity E w)

variable {E w}

theorem quotientOutMembership (q : subgroupOfInProof E w) : quotientOutInProof_2 E w q ∈ mvPowerSeriesIdentity E w := (Quotient.out q).2

theorem quotientOutIdentity_3 {σ : N ≃ₐ[E] N} (hσ : σ ∈ mvPowerSeriesIdentity E w) {x : N}
    (hx : ∀ ι ∈ valuationLtOne_11 E w, ι x = x) : quotientOutInProof_2 E w (QuotientGroup.mk ⟨σ, hσ⟩) x = σ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((valuationLtOne_11 E w).subgroupOf (mvPowerSeriesIdentity E w))
    (⟨σ, hσ⟩ : mvPowerSeriesIdentity E w)
  rw [quotientOutInProof_2, hh, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem quotientOutIdentity_2 {ρ : N ≃ₐ[E] N} (hρ : ρ ∈ mvPowerSeriesIdentity E w) (q : subgroupOfInProof E w) {x : N}
    (hx : ∀ ι ∈ valuationLtOne_11 E w, ι x = x) :
    ρ (quotientOutInProof_2 E w q x) = quotientOutInProof_2 E w ((⟨ρ, hρ⟩ : mvPowerSeriesIdentity E w) • q) x := by
  have key : ∀ g : mvPowerSeriesIdentity E w, quotientOutInProof_2 E w (QuotientGroup.mk g) x = (g : N ≃ₐ[E] N) x :=
    fun g => quotientOutIdentity_3 g.2 hx
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, key]
  rfl

variable [FiniteDimensional E N]

theorem rootValuationSubringMem {τ : N ≃ₐ[E] N} (hτ : τ ∈ mvPowerSeriesIdentity E w)
    (h : ∀ x, w x ≤ 1 → (∀ ι ∈ valuationLtOne_11 E w, ι x = x) → w (τ x - x) < 1) : τ ∈ valuationLtOne_11 E w := by
  classical
  refine ⟨hτ, fun x hx => ?_⟩
  let root : valuationLtOne_11 E w → w.valuationSubring := fun ι =>
    ⟨(ι : N ≃ₐ[E] N) x, (w.mem_valuationSubring_iff _).2 ((ι.2.1 x).trans_le hx)⟩
  let P : N[X] := (∏ ι : valuationLtOne_11 E w, (X - C (root ι))).map w.valuationSubring.subtype
  have hP : P = ∏ ι : valuationLtOne_11 E w, (X - C ((ι : N ≃ₐ[E] N) x)) := by
    simp [P, root, Polynomial.map_prod]
  have hbound : ∀ k, w (P.coeff k) ≤ 1 := fun k => by
    rw [Polynomial.coeff_map]
    exact (w.mem_valuationSubring_iff _).1 (Subtype.prop _)
  have hfix : ∀ k, ∀ ι ∈ valuationLtOne_11 E w, ι (P.coeff k) = P.coeff k := by
    intro k ι hι
    have hmapImpl : P.map (ι : N →+* N) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨ι, hι⟩ : valuationLtOne_11 E w)) _ _ (fun _ => rfl)
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) hmapImpl
  have hzeroImpl : P.eval x = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have hInlEqBy : w (τ x) ≤ 1 := (hτ x).trans_le hx
  have hMinpolyNePolynomial : (P.map (τ : N →+* N)).eval (τ x) = 0 := by
    rw [Polynomial.eval_map, show τ x = (τ : N →+* N) x from rfl, Polynomial.eval₂_at_apply,
      hzeroImpl, map_zero]
  have finsuppSingle_53 : w (P.eval (τ x)) < 1 := by
    have e1 := Polynomial.eval_eq_sum_range' (p := P) (n := P.natDegree + 1) (by omega) (τ x)
    have e2 := Polynomial.eval_eq_sum_range' (p := P.map (τ : N →+* N)) (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le) (τ x)
    have hdiff : P.eval (τ x) = ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i - τ (P.coeff i)) * τ x ^ i := by
      calc P.eval (τ x) = P.eval (τ x) - (P.map (τ : N →+* N)).eval (τ x) := by
            rw [hMinpolyNePolynomial, sub_zero]
        _ = _ := by
            rw [e1, e2, ← Finset.sum_sub_distrib]
            simp only [Polynomial.coeff_map, RingHom.coe_coe, sub_mul]
    rw [hdiff]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hInlEqBy)).trans_lt
      (h _ (hbound i) (hfix i))
  have hprodImpl : P.eval (τ x) = ∏ ι : valuationLtOne_11 E w, (τ x - (ι : N ≃ₐ[E] N) x) := by
    rw [hP, Polynomial.eval_prod]
    simp
  obtain ⟨ι, hι⟩ : ∃ ι : valuationLtOne_11 E w, w (τ x - (ι : N ≃ₐ[E] N) x) < 1 := by
    by_contra hallImpl
    push Not at hallImpl
    rw [hprodImpl, map_prod] at finsuppSingle_53
    exact (Finset.one_le_prod fun i _ => hallImpl i).not_gt finsuppSingle_53
  have hsum := w.map_add_lt hι (ι.2.2 x hx)
  rwa [sub_add_sub_cancel] at hsum

instance : Fintype (subgroupOfInProof E w) := Fintype.ofFinite _

variable (E w) in
def trace (x : N) : N := ∑ q : subgroupOfInProof E w, quotientOutInProof_2 E w q x

theorem traceIdentity_46 {x : N} (hx : ∀ ι ∈ valuationLtOne_11 E w, ι x = x) {ρ : N ≃ₐ[E] N}
    (hρ : ρ ∈ mvPowerSeriesIdentity E w) : ρ (trace E w x) = trace E w x := by
  rw [trace, map_sum]
  simp_rw [quotientOutIdentity_2 hρ _ hx]
  exact Fintype.sum_bijective _ (MulAction.bijective (⟨ρ, hρ⟩ : mvPowerSeriesIdentity E w)) _ _ (fun _ => rfl)

end Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
