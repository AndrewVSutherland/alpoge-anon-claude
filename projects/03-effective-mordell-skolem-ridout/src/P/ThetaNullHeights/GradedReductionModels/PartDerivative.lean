module
public import P.ThetaNullHeights.SiegelMatrices.ComapSubmodule

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def derivationDualNumber (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem inlIdentity_79 (z : DualNumber R) : derivationDualNumber R z = inl z.snd := rfl

noncomputable def dualNumber_25 (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem kaehlerDifferentialEqDerivative (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def subgroupGtArithmeticAction (π : B →+* R) : BaseRedAlgebraMapOnFunData 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := dualNumber_25 π
  polynomialIdentityEqAlgebraMap_2 b := by simp [dualNumber_25]
  injective := inl_injective
  hAdjoinEqTop := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • dualNumber_25 π X := by
      ext <;> simp [dualNumber_25, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  liftedAlgebraHsurj _ := ⊤
  chartImpl _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  oMembership_2 _ := trivial
  hPoleEqOne := rfl
  hRedMemGrade _ _ _ := trivial
  hChartLeOverlap _ _ := le_rfl
  hChartLeOverlap_2 _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  hMulMembership _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  derivationInProof_7 _ := derivative'
  field _ := derivationDualNumber R
  hFieldEqRed _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [dualNumber_25, inlIdentity_79, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : derivationDualNumber R (dualNumber_25 π X) = dualNumber_25 π (derivative' X) := by
        simp [dualNumber_25, inlIdentity_79]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  hChartMembership_2 _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using kaehlerDifferentialEqDerivative v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def dualNumber_11 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def onBaseMapRingHom (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (subgroupGtArithmeticAction π).OnBaseAlgebraMapRedOnFunData (subgroupGtArithmeticAction π') where
  onBase := ψ
  hMap_67 := mapRingHom ψ
  mvPolynomialInProof_36 := φ
  onFun := dualNumber_11 φ
  matrix := 1
  hAlgebraMapIdentity_5 b := by simp
  hOnFunEqAlgebraMap r := by ext <;> simp [algebraMap_eq_inl, dualNumber_11]
  hRedEqOnFun v := by
    have : (dualNumber_25 π').comp (mapRingHom ψ) = (dualNumber_11 φ).comp (dualNumber_25 π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [dualNumber_25, dualNumber_11, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  hMem_8 _ _ _ := trivial
  hChartMembership_3 _ _ _ := trivial
  hOnFunEqPole _ := map_one _
  hFieldEqMatrix b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [subgroupGtArithmeticAction, inlIdentity_79, dualNumber_11]

theorem vMemAddSubgroup (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def depInProof_18 (π : B →+* R) : (subgroupGtArithmeticAction π).DegreeAlgebraMapMemAlgebraMapOnFun where
  integerInProof_6 d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  hAddSubgroupEqTop_2 := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  hAddSubgroupEqTop := top_unique fun v _ => vMemAddSubgroup v
  hMem_10 _ v _ := by simpa [subgroupGtArithmeticAction] using vMemAddSubgroup v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def funcDualNumber (π : B →+* R) : (subgroupGtArithmeticAction π).FuncFormFormsOnFunData Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (subgroupGtArithmeticAction π).formsImpl.subtype

theorem condDualNumber (π : B →+* R) : (funcDualNumber π).ArithmeticCondition := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [funcDualNumber, Subsingleton.elim a 0]

noncomputable def partDerivative (O : Type) [CommRing O] :
    PartDerivationExpandOnFunData O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  hPartIdentity _ _ := by simp
  expand b := by simpa using kaehlerDifferentialEqDerivative b

end Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory
