module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
public import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.SupportLeUniv
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_30

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def rootSharpMordellConjecture_3 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (L : VectorModPow p m → MatrixZModCondition M) (D : ℕ) : VectorModPow p m → List (VectorModPow p m × PrimeFieldClosure p) → (mvPolynomialMatrix M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then rootSharpMordellConjecture_3 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * rootSharpMordellConjecture_3 L D (v + l.1) u

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem indicatorIdentity_9 (D : ℕ) (v : VectorModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) : X.maxLeRange D v u = rootSharpMordellConjecture_3 X.mvPolynomialInProof_3 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [SubfieldActSubgroupZModModulesData.maxLeRange, rootSharpMordellConjecture_3, ih]

theorem unitsIdentity_7 {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (L : VectorModPow p m → MatrixZModCondition M)
    (D : ℕ) (v : VectorModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    Units.map (appIdentitySub Φ).toMonoidHom (rootSharpMordellConjecture_3 L D v u) = rootSharpMordellConjecture_3 (fun w => MatrixZModCondition.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, MatrixZModCondition.unitsEqTor, MatrixZModCondition.unitsEqTor, ih]

theorem nilConsMem {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (L L' : VectorModPow p m → MatrixZModCondition M) (g : stableGLModPow p m) (P : AddSubmonoid (VectorModPow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, rootSharpMordellConjecture_3 L D v u = rootSharpMordellConjecture_3 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hvImpl
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvImpl (hu l List.mem_cons_self)
    simp only [List.map_cons, rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v hvImpl
    · rw [hL v hvImpl, hL _ hl, ih _ hl, map_add]

theorem mapListSumMapMapGt (g : stableGLModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) : supportLeUniv (u.map fun l => (g.1 l.1, l.2)) = g.1 (supportLeUniv u) := by
  rw [supportLeUniv, supportLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem pMembership_4 {P : AddSubmonoid (VectorModPow p m)} {u : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ u, l.1 ∈ P) : supportLeUniv u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem mvPolynomialIdentity_48 (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : X.finrankEqSubmodule D u = subgroupSub (X.maxLeRange D 0 u) • (X.mvPolynomialInProof_3 (supportLeUniv u)).up := by
  have h := X.submoduleEqSubgroupSub D 0 u
  rwa [submoduleEqZ, map_one, one_smul, zero_add] at h

theorem isHomogeneousEqMvPolynomial {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (D : ℕ)
    (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    isHomogeneousInProof hΦ (X.finrankEqSubmodule D u) = subgroupSub (rootSharpMordellConjecture_3 (fun w => MatrixZModCondition.map hΦ (X.mvPolynomialInProof_3 w)) D 0 u) • (MatrixZModCondition.map hΦ (X.mvPolynomialInProof_3 (supportLeUniv u))).up := by
  rw [mvPolynomialIdentity_48, isHomogeneousEqSubgroupSub, indicatorIdentity_9, unitsIdentity_7]
  rfl

theorem actIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (g : stableGLModPow p m) (x : Ω.F) :
    isHomogeneousInProof hΦ (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp hΦ) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem isHomogeneousIdentity_2 {M M' M'' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} {Ψ : M'.toSubmoduleSystem.Hom M''.toSubmoduleSystem}
    (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ) (x : M.F) : isHomogeneousInProof (hΦ.comp hΨ) x = isHomogeneousInProof hΨ (isHomogeneousInProof hΦ x) :=
  L2Filtration.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem wIdentity_18 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {w : VectorModPow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hAlgebraMapNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hAlgebraMapNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem mulIdentityMulOneEq {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) : valuationStrictBound s (hyp 1 0) = hyp 1 i := by
  rw [mulIdentity_72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (basisVec _) = basisVec l
      rw [hs, Equiv.swap_apply_self]

theorem isHomogeneousEqAevalIdentity {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) (z : subringInProof_5 p m → M.F)
    (hz : ∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = z N) {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {w : VectorModPow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    isHomogeneousInProof ((X.act.coneStep s).comp hφ) (X.mvPolynomialInProof_3 w).up = z (aevalIdentity_2 (basisVec i + w)) ∧
      isHomogeneousInProof ((X.act.coneStep s).comp hφ) (X.mvPolynomialInProof_3 w).totalDegreeIffEval = z (hyp 1 i) := by
  constructor
  · change isHomogeneousInProof _ (X.ζ (aevalIdentity_2 (basisVec 0 + w.erase 0))) = _
    rw [← actIdentity_4, X.zModSubfieldEq s (.inl (Submodule.fg_span_singleton _)), spanIdentity_21, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), wIdentity_18 hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change isHomogeneousInProof _ (X.ζ (hyp 1 0)) = _
    rw [← actIdentity_4, X.zModSubfieldEq s (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0)), mulIdentityMulOneEq hs]
    exact hz _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 i))

omit [Fact p.Prime] in
theorem addIdentity_300 (ι : ℕ ↪ ℕ) (a b : VectorModPow p m) : isHomogeneousIdentity ι (a + b) = isHomogeneousIdentity ι a + isHomogeneousIdentity ι b := by
  funext ω
  simp [isHomogeneousIdentity, ResidueGeometry.linearForm, Finsupp.sum_add_index', add_mul]

def addSubmonoidSubmoduleSubfield (h : subgroupEquiv) (g : stableGLModPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (VectorModPow p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ moveVar h (isHomogeneousIdentity ι w) = isHomogeneousIdentity ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, algebraicIndependentElim, swapApplyEqIff_4, swapApplyEqIff_3, ha⟩ ⟨b0Impl, bi, swapApplyEqIff_2, swapApplyEqIff_5, hb⟩
    refine ⟨by simp [a0, b0Impl], by simp [algebraicIndependentElim, bi], by simp [swapApplyEqIff_4, swapApplyEqIff_2], by simp [swapApplyEqIff_3, swapApplyEqIff_5], ?_⟩
    rw [map_add, addIdentity_300, addIdentity_300, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [isHomogeneousIdentity, ResidueGeometry.linearForm]

end PrimeNeZeroCondition_30

open PrimeNeZeroCondition_30 in
theorem lamAct : PrimeNeZeroCondition_30 := by
  intro hHZ lamInProof_118 p _ _ W _ D S U lam m hU hUI epInProof_3 ι Ω κ X φ hφ zetaInProof_5 h g s i E u hs hi0Impl hu heiImpl hfix
  let K := (X.act.coneStep s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ addSubmonoidSubmoduleSubfield h g ι i := hu
  have hL : ∀ w ∈ addSubmonoidSubmoduleSubfield h g ι i, MatrixZModCondition.map (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w) = MatrixZModCondition.map K (X.mvPolynomialInProof_3 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hvImpl⟩
    obtain ⟨up, totalDegreeIffEval⟩ := isHomogeneousEqAevalIdentity X hφ _ zetaInProof_5 hs h0 hi
    obtain ⟨up', hAddEqCastLe⟩ := isHomogeneousEqAevalIdentity X hφ _ zetaInProof_5 hs hg0 hgi
    refine MatrixZModCondition.ext ?_ ?_
    · change isHomogeneousInProof (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w).up = isHomogeneousInProof K (X.mvPolynomialInProof_3 (g.1 w)).up
      rw [isHomogeneousIdentity_2 K (W.rank_act h), up, up']
      have e := lamInProof_118 p W D S U lam m hU hUI epInProof_3 ι h (basisVec i + w) (basisVec i + g.1 w) (m + 1)
        (isUnitOneDFunLike (l := i) (by simp [hi])) (isUnitOneDFunLike (l := i) (by simp [hgi])) le_rfl
        (by rw [addIdentity_300, addIdentity_300, ← hvImpl]; exact congrArg (· + moveVar h (isHomogeneousIdentity ι w)) heiImpl)
      rwa [addEqSpan, addEqSpan] at e
    · change isHomogeneousInProof (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w).totalDegreeIffEval = isHomogeneousInProof K (X.mvPolynomialInProof_3 (g.1 w)).totalDegreeIffEval
      rw [isHomogeneousIdentity_2 K (W.rank_act h), totalDegreeIffEval, hAddEqCastLe]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI epInProof_3).2
  rw [actIdentity_4, actIdentity_4, show h • isHomogeneousInProof K (X.finrankEqSubmodule E u) = isHomogeneousInProof (K.comp (W.rank_act h)) (X.finrankEqSubmodule E u) from
    L2Filtration.ext (funext fun _ => rfl), isHomogeneousEqMvPolynomial, isHomogeneousEqMvPolynomial, nilConsMem _ (fun w => MatrixZModCondition.map K (X.mvPolynomialInProof_3 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    mapListSumMapMapGt, hL _ (pMembership_4 hu')]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
