import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {submoduleInProof submoduleCharZero : Type} [Field submoduleInProof] [Field submoduleCharZero] [DecidableEq submoduleInProof] [DecidableEq submoduleCharZero]
  (φ : submoduleInProof →+* submoduleCharZero) (l : submoduleInProof)
  (m : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule (φ l)).toAffine.Point)

def SubmoduleToAffineCondition : Prop :=
  ∀ (x y : submoduleInProof) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
    ∃ h' : (weierstrassCurveSubmodule (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem pointSubmoduleIdentity_23 (hm : SubmoduleToAffineCondition φ l m) (P : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (m P) = φ (pointSubmodule P) := by
  cases P with
  | zero =>
    show pointSubmodule (m 0) = φ (pointSubmodule (0 : (weierstrassCurveSubmodule l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem addSubgroupCoeMapEq (hinj : Function.Injective m) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) :
    toAffinePoint_12 (φ l) (C.map m) = m '' toAffinePoint_12 l C := by
  simp only [toAffinePoint_12, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem subsetToFinite_2 (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : (toAffinePoint_12 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (weierstrassCurveSubmodule l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem evalIdentity_260 (x : submoduleInProof) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem derivativeIdentity_67 (x : submoduleInProof) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem algebraMapEqZero_8 (hm : SubmoduleToAffineCondition φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (g : submoduleInProof → submoduleInProof) (g' : submoduleCharZero → submoduleCharZero)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ toAffinePoint_12 (φ l) (C.map m), g' (pointSubmodule T) = φ (∑ᶠ T ∈ toAffinePoint_12 l C, g (pointSubmodule T)) := by
  rw [addSubgroupCoeMapEq φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ toAffinePoint_12 l C, g (pointSubmodule T)) = (φ : submoduleInProof →+ submoduleCharZero) (∑ᶠ T ∈ toAffinePoint_12 l C, g (pointSubmodule T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (subsetToFinite_2 l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [pointSubmoduleIdentity_23 φ l m hm, hg]
  rfl

theorem valuationIdentityEqComapDistinct (hinj : Function.Injective m) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) :
    valuationIdentity (φ l) (C.map m) = valuationIdentity l C :=
  AddSubgroup.card_map_of_injective hinj

theorem elimGtIdentity (hm : SubmoduleToAffineCondition φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (i : Fin 5) :
    elimGt (φ l) (C.map m) i = φ (elimGt l C i) := by
  have hsx : mvPolynomialBound_2 (φ l) (C.map m) = φ (mvPolynomialBound_2 l C) :=
    algebraMapEqZero_8 φ l m hm hinj C id id (fun _ => rfl)
  have ht1Impl : linearIndependentIff (φ l) (C.map m) = φ (linearIndependentIff l C) := by
    unfold linearIndependentIff
    exact algebraMapEqZero_8 φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (derivativeIdentity_67 φ l)
  have ht2Impl : spanIff (φ l) (C.map m) = φ (spanIff l C) := by
    unfold spanIff
    exact algebraMapEqZero_8 φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, evalIdentity_260 φ l, derivativeIdentity_67 φ l])
  have ho : ((valuationIdentity (φ l) (C.map m) : ℕ) : submoduleCharZero) = φ (valuationIdentity l C : submoduleInProof) := by
    rw [valuationIdentityEqComapDistinct φ l m hinj C, map_natCast]
  have ha2Impl : arrIdentity (φ l) = φ (arrIdentity l) := by simp [arrIdentity]
  fin_cases i
  · rfl
  · simp [elimGt, a, map_div₀, map_ofNat]
  · simp only [elimGt, P, p]
    rw [hsx, ho, ha2Impl]; simp [map_div₀, map_ofNat]
  · simp only [elimGt, Q]
    rw [ht1Impl, ho, ha2Impl]; simp [map_div₀, map_ofNat]
  · simp only [elimGt, R]
    rw [ht1Impl, ht2Impl, ho, ha2Impl]; simp [map_div₀, map_ofNat]

theorem unfoldFinprodMemImageEq (hm : SubmoduleToAffineCondition φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    MvPolynomialIsHomogeneousCondition_2 (φ l) (C.map m) = (MvPolynomialIsHomogeneousCondition_2 l C).map φ := by
  unfold MvPolynomialIsHomogeneousCondition_2
  rw [addSubgroupCoeMapEq φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (pointSubmodule T)))
    (Polynomial.mapRingHom φ).toMonoidHom (subsetToFinite_2 l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [pointSubmoduleIdentity_23 φ l m hm]
  simp

end Nat

theorem h1EqH2 {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory
