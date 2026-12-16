module

public import P.ResidueGeometry.GroupActionModules.SupportLeUniv
public import P.ResidueGeometry.GroupActionModules.ColIdentityCoeff
import P.ResidueGeometry.GroupActionModules.EraseNeTor
import P.ResidueGeometry.GroupActionModules.MapEqConsIffDiteEqRight

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

abbrev toAffinePoint_9 (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → PrimeFieldClosure p) →₀ VectorModPow p m
def finiteDimensionalAdjoin (𝔴 : submoduleSubfieldSubfield_2 p m ι) : toAffinePoint_9 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def derivMemW (x : toAffinePoint_9 p m ι) : submoduleSubfieldSubfield_2 p m ι := x.support.toList.map fun t => (x t, t)
def smImpl (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : toAffinePoint_9 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem xIdentity_44 (x : toAffinePoint_9 p m ι) : finiteDimensionalAdjoin (derivMemW x) = x := by
  simp only [finiteDimensionalAdjoin, derivMemW, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem addIdentity_112 (𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι) : finiteDimensionalAdjoin (𝔴 ++ mulIdentity_1576) = finiteDimensionalAdjoin 𝔴 + finiteDimensionalAdjoin mulIdentity_1576 := by simp [finiteDimensionalAdjoin]
theorem addIdentity_37 (χ χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : smImpl (χ + χ') w = smImpl χ w + smImpl χ' w := by
  ext; simp [smImpl, add_smul]
theorem submoduleSubfieldSubfieldEq (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : smImpl (-χ) w = -smImpl χ w := by
  ext; simp [smImpl, neg_smul]
theorem subringMvPowerSeries_3 (w : VectorModPow p m) : smImpl (0 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) w = 0 := by simp [smImpl]
theorem colIdentityEqFinsupp (z : ℤ) (t : ι → PrimeFieldClosure p) (w : VectorModPow p m) :
    smImpl (z • colIdentity t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [smImpl, colIdentity, Finsupp.single_apply, h]
theorem finsuppIdentity_17 (l : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (l :: 𝔴) = Finsupp.single l.2 l.1 + finiteDimensionalAdjoin 𝔴 := by simp [finiteDimensionalAdjoin]
theorem coeffIdentity_20 (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) (t : ι → PrimeFieldClosure p) :
    smImpl χ w t = χ.coeff t • w := rfl
theorem colIdentityEqMapDomain (s : ι → PrimeFieldClosure p) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) :
    smImpl (colIdentity s * χ) w = (smImpl χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [smImpl]
  | add f g hf hg => rw [mul_add, addIdentity_37, addIdentity_37, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [smImpl, colIdentity, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem memMapSubfieldEq {x : toAffinePoint_9 p m ι} {l : VectorModPow p m × (ι → PrimeFieldClosure p)} (h : l ∈ derivMemW x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem submoduleSubfieldEqZero_2 {a b : ℕ} (hab : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → PrimeFieldClosure p) : (smImpl χ (basisVec b) + y : toAffinePoint_9 p m ι) t a = 0 := by
  simp [coeffIdentity_20, hy, Finsupp.single_eq_of_ne hab]
private theorem mulEqMapDomain (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (𝔴.map fun l => (l.1, s * l.2)) = (finiteDimensionalAdjoin 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l 𝔴 ih =>
    rw [List.map_cons, finsuppIdentity_17, finsuppIdentity_17, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def aevalIff_3 (a b : ℕ) : toAffinePoint_9 p m ι →+ toAffinePoint_9 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVec b : VectorModPow p m)).toAddMonoidHom
private theorem aevalIffEqSubmoduleSubfield (a b : ℕ) (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) :
    aevalIff_3 a b x t = x t a • basisVec b := rfl
private theorem flatMapEqAevalIff (a b : ℕ) (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (𝔴.flatMap fun l => [l, (l.1 a • basisVec b, s * l.2)]) =
      finiteDimensionalAdjoin 𝔴 + (aevalIff_3 a b (finiteDimensionalAdjoin 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, addIdentity_112, ih, finsuppIdentity_17, finsuppIdentity_17, finsuppIdentity_17, map_add, Finsupp.mapDomain_add]
    simp [finiteDimensionalAdjoin, aevalIff_3, Finsupp.mapDomain_single]
    abel

namespace SubfieldActSubgroupZModModulesData
private theorem valuationBoundErase (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) :
    AtTopCondition p (X.valuationBound_13 (derivMemW x)) (X.valuationBound_13 ((x t, t) :: derivMemW (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact AtTopCondition.of_eqImpl fun D i => by
      rw [valuationBoundEqGam, ht, gamEqOne_2, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : derivMemW (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [derivMemW, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.valuationBound_47 ?_
  rw [e, derivMemW]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def mvPolynomialInProof_10 (x : toAffinePoint_9 p m ι) : ℕ → ι → subgroupInProof_17 (Ω.Sub Unit) := X.subInProof_11 (derivMemW x)
def pxImpl (x : toAffinePoint_9 p m ι) : ℕ → ι → Ω.F := X.valuationBound_13 (derivMemW x)
theorem valuationBound_35 (𝔴 : submoduleSubfieldSubfield_2 p m ι) : AtTopCondition p (X.valuationBound_13 𝔴) (X.pxImpl (finiteDimensionalAdjoin 𝔴)) := by
  induction 𝔴 with
  | nil => exact AtTopCondition.of_eqImpl fun D i => by simp [pxImpl, finiteDimensionalAdjoin, derivMemW]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [finsuppIdentity_17]
    refine (AtTopCondition.of_eqImpl fun D i => X.valuationBoundEqGam _ _ D i).trans <|
      (ih.smul fun D i => X.gam 0 w D (t i)).trans <|
      ((X.valuationBoundErase _ t).smul fun D i => X.gam 0 w D (t i)).trans <|
      (AtTopCondition.of_eqImpl fun D i => ?_).trans (X.valuationBoundErase _ t).symm
    simp [valuationBoundEqGam, ← mul_smul, ← gamIdentity_7, Finsupp.erase_add]
theorem aevalIdentityIdentity_18 (D : ℕ) (i : ι) : X.pxImpl (0 : toAffinePoint_9 p m ι) D i = X.ζ (aevalIdentity_2 (basisVec 0)) := by
  simp [pxImpl, derivMemW, valuationBoundEqAevalIdentity]
theorem addGt_32 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (x : toAffinePoint_9 p m ι) :
    AtTopCondition p (fun D i => X.subInProof_11 𝔴 D i • X.pxImpl x D i) (X.pxImpl (finiteDimensionalAdjoin 𝔴 + x)) := by
  have h := X.valuationBound_35 (𝔴 ++ derivMemW x)
  rw [addIdentity_112, xIdentity_44] at h
  exact (AtTopCondition.of_eqImpl fun D i => (X.valuationBoundIdentity_23 𝔴 (derivMemW x) D i).symm).trans h
theorem mvPolynomialGt_5 (x y : toAffinePoint_9 p m ι) : AtTopCondition p (fun D i => X.mvPolynomialInProof_10 x D i • X.pxImpl y D i) (X.pxImpl (x + y)) := by
  have h := X.addGt_32 (derivMemW x) y
  rw [xIdentity_44] at h
  exact h
theorem mvPolynomialIdentity_116 (x : toAffinePoint_9 p m ι) (D : ℕ) (i : ι) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 0) :
    X.mvPolynomialInProof_10 x D i • X.ζ N = X.ζ N := by
  simp only [mvPolynomialInProof_10, subInProof_11, subInProof_6]
  generalize (derivMemW x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.gamIdentity_10 0 _ D _ h hN]
theorem subfieldGtMvPolynomial (w : VectorModPow p m) :
    AtTopCondition p (X.pxImpl (Finsupp.single (1 : ι → PrimeFieldClosure p) w)) fun _ _ => (X.mvPolynomialInProof_3 w).up := by
  have h := (X.valuationBound_35 [(w, (1 : ι → PrimeFieldClosure p))]).symm
  rw [show finiteDimensionalAdjoin [(w, (1 : ι → PrimeFieldClosure p))] = Finsupp.single 1 w by simp [finiteDimensionalAdjoin]] at h
  refine h.trans (AtTopCondition.of_eqImpl fun D i => ?_)
  simp [valuationBoundEqGam, valuationBoundEqAevalIdentity, gam, submoduleEqMvPolynomial]
theorem overInProof_11 {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : toAffinePoint_9 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.pxImpl x D i) := by
  show X.Over 𝒩 (X.finrankEqSubmodule D ((derivMemW x).at i))
  refine X.overInProof_9 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [memMapSubfieldEq hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem torGt (r : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D i => subgroupSub ((X.nlImpl a).tor p D (r i)) • X.pxImpl (smImpl χ (basisVec a) + y) D i)
    (X.pxImpl (smImpl (colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVec a) + y)) := by
  have c₁ : ∀ D i, EraseNeCondition (X.powBoundInProof_16 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i) :=
    X.powBoundInProof_290 fun z hz l hl h => by
      rw [memMapSubfieldEq hz, coeffIdentity_20] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, EraseNeCondition (X.powBoundInProof_16 (Finsupp.single a 1)) (X.mvPolynomialInProof_10 y D i) :=
    X.powBoundInProof_290 fun z hz l hl h => by
      rw [memMapSubfieldEq hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have hPrimrecSuccEqZero_9 : AtTopOfForallCondition (X.nlImpl 0) p (X.pxImpl y) := X.valuationBound_38 _
  have hay : AtTopOfForallCondition (X.powBoundInProof_16 (Finsupp.single a 1)) p (X.pxImpl y) :=
    (AtTopOfForallCondition.zeroDivStab (y := fun _ _ => X.ζ (aevalIdentity_2 (basisVec 0))) fun _ _ =>
      X.powBoundInProof_24 (aevalIdentity_59 _) (aevalIdentitySubmoduleSubfield_2 _ 0)).monoMatrixGt c₂
  have h0q : AtTopOfForallCondition (X.nlImpl 0) p fun D i => X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i • X.pxImpl y D i :=
    funext₂ (X.valuationBoundIdentity_23 (derivMemW (smImpl χ (basisVec a))) (derivMemW y)) ▸ X.valuationBound_38 _
  have haq : AtTopOfForallCondition (X.powBoundInProof_16 (Finsupp.single a 1)) p fun D i => X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i • X.pxImpl y D i := by
    have := X.powBoundInProof_167 ((X.powBoundInProof_167 hPrimrecSuccEqZero_9 hay).monoMatrixGt c₁) (X.powBoundInProof_180 h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, subgroupSub ((X.powBoundInProof_16 (Finsupp.single a 1)).tor p D (r i)) • X.pxImpl y D i = X.pxImpl y D i :=
    fun D i => by
      show _ • (X.mvPolynomialInProof_10 y D i • X.ζ (aevalIdentity_2 (basisVec 0))) = X.mvPolynomialInProof_10 y D i • X.ζ (aevalIdentity_2 (basisVec 0))
      rw [← mul_smul, ← (c₂ D i).torIdentity_2, mul_smul]
      exact congrArg (X.mvPolynomialInProof_10 y D i • ·) (X.powBoundEqAevalIdentity _ 0 D _)
  refine ((X.mvPolynomialGt_5 _ y).symm.smul fun D i => subgroupSub ((X.nlImpl a).tor p D (r i))).trans ?_
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans
    (((X.powBoundGt h0q haq r).smul fun D i =>
      (subgroupSub ((X.powBoundInProof_16 (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, nlImpl]
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans
    (((X.powBoundGt hPrimrecSuccEqZero_9 hay r).smul fun D i =>
      (subgroupSub ((X.powBoundInProof_16 (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i).trans ?_)
  · rw [← mul_smul (subgroupSub _) (X.mvPolynomialInProof_10 _ D i), ← (c₁ D i).torIdentity_2]
    simp only [mul_smul]
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans ((X.addGt_32 ((derivMemW (smImpl χ (basisVec a))).map fun l =>
    (l.1, (fun i => (r i : PrimeFieldClosure p)) * l.2)) y).trans (AtTopCondition.of_eqImpl fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.torEqSubfield_2, map_inv, mul_smul, mul_smul]
    rfl
  · rw [mulEqMapDomain, xIdentity_44, colIdentityEqMapDomain]
theorem gamGt_3 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    AtTopCondition p (fun D i => X.gam a (basisVec b) D (s i) • X.pxImpl (smImpl χ (basisVec a) + y) D i)
      (X.pxImpl (smImpl χ (basisVec a) + (smImpl (colIdentity s * χ) (basisVec b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (PrimeFieldClosure p)ˣ, ∀ i, s i ≠ 0 → (r i : PrimeFieldClosure p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : PrimeFieldClosure p) else 1) * (fun i => (r i : PrimeFieldClosure p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have hcar : aevalIff_3 a b (smImpl (colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVec a) + y) =
      smImpl (colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVec b) := by
    ext t : 1
    simp [aevalIffEqSubmoduleSubfield, coeffIdentity_20, hy]
  let S := fun D i => subgroupSub ((X.nlImpl a).tor p D (r i))
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans <|
    ((X.torGt ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (submoduleInProof_42 a (basisVec b))).trans <|
    (AtTopCondition.of_eqImpl fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.submoduleEqValuationBound ha hb hab s _ D i))).trans <|
    ((X.valuationBound_35 _).smul fun D i => (S D i)⁻¹).trans <|
    (AtTopCondition.of_eqImpl fun D i => ?_).trans <|
    ((X.torGt ha χ (submoduleSubfieldEqZero_2 hab (colIdentity s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    AtTopCondition.of_eqImpl fun D i => inv_smul_smul _ _
  · unfold gam
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [flatMapEqAevalIff, xIdentity_44, hcar, ← colIdentityEqMapDomain, ← mul_assoc, ← colIdentityIdentity, hs, add_comm (smImpl _ (basisVec b)),
      add_assoc]
theorem gamGt_4 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    AtTopCondition p (fun D i => (X.gam a (basisVec b) D (s i))⁻¹ • X.pxImpl (smImpl χ (basisVec a) + y) D i)
      (X.pxImpl (smImpl χ (basisVec a) + (smImpl (-(colIdentity s * χ)) (basisVec b) + y))) := by
  have h := X.gamGt_3 ha χ (submoduleSubfieldEqZero_2 hab (-(colIdentity s * χ)) hy) hb hab s
  refine ((h.trans (AtTopCondition.of_eqImpl fun D i => by rw [submoduleSubfieldSubfieldEq, add_neg_cancel_left])).smul fun D i =>
    (X.gam a (basisVec b) D (s i))⁻¹).symm.trans (AtTopCondition.of_eqImpl fun D i => inv_smul_smul _ _)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
