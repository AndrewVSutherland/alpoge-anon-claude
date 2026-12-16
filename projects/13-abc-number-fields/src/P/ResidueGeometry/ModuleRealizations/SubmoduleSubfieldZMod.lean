import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldSubfield
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition
import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_10

variable {p m : ℕ}

theorem submoduleSubfieldIdentity_4 {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (basisVec a) =
    basisVec a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem mulIdentityMulOneEq {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    valuationStrictBound s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mulIdentity_72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (basisVec _) = basisVec l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem subfieldIdentity_13 (X : SubfieldActSubgroupZModModulesData m Ω κ) {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.subfieldInProof_8 s (X.nlImpl a) = X.nlImpl a := by
  refine MatrixZModCondition.ext ?_ ?_
  · change X.act.linearMapIff s (X.nlImpl a).up = (X.nlImpl a).up
    rw [X.aevalIdentityIdentity_2, X.zMod_5 s _ (.inl (Submodule.fg_span_singleton _)), aevalIdentity_2, spanIdentity_21,
        Set.image_singleton,
      submoduleSubfieldIdentity_4 hs ha0 hai]
  · change X.act.linearMapIff s (X.nlImpl a).totalDegreeIffEval = (X.nlImpl a).totalDegreeIffEval
    rw [X.submoduleIdentityPowBoundEq, X.zMod_5 s _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a)), mulIdentityMulOneEq hs ha0 hai]

end PrimeSubfieldCondition_10

open PrimeSubfieldCondition_10 in
theorem commSubgroupSub : PrimeSubfieldCondition_10 := by
  intro hNlt p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y =
      subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y := fun D => by
    rw [smul_smul, X.torEqSubfield, subfieldIdentity_13 X hs ha0 hai, mul_smul, hy]
  have hT' : AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNlt p Ω _).2.1 _ _ hT hT').symm

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def PrimeSubfieldCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (Λ : LineRealZMODConditionIntRuleData X) (s : stableGLModPow p m) (i : ℕ)
  (v : IsUnitRealZMODConditionCarrier p) (j : ℕ), EquivSwapCondition s i → v 0 = 0 → v i = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
  X.Over {N | FinrankIdentityCondition 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec i) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec i)) =
      X.a s • Λ.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec i))

def PrimeSubgroupZModCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : stableGLModPow p m, EquivSwapCondition s i

def PrimeSubgroupZModCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (i : ℕ),
    v 0 = 0 →
  g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 → v.IsUnitRealZMODConditionCondition →
  (sumMvPolynomial g v) 0 = 0 ∧ (sumMvPolynomial g v).IsUnitRealZMODConditionCondition ∧
      ((∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0) → (sumMvPolynomial g v) i = 0) ∧
    ∀ c : WittVectorSubfieldCarrier p, sumMvPolynomial g (c • v) = c • sumMvPolynomial g v

def PrimeNeZeroCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : subgroupEquiv) (L : Finset ℕ),
  ∃ i ∉ L, moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) ∧ ∀ x : W.M.F,
      ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x

def PrimeNeZeroCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense]
    (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ∧
      ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)))

def PrimeNeZeroCondition_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense]
    (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : subgroupEquiv) (a a' : VectorModPow p m) (j : ℕ), SubgroupZModFinrankIdentityCondition a → SubgroupZModFinrankIdentityCondition a' → j ≤ m + 1 → moveVar h (isHomogeneousIdentity ι a) =
      isHomogeneousIdentity ι a' →
    h • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a j) = S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a' j)

def PrimeSubmoduleSubfieldCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODConditionCarrier p),
  ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • basisVec k) ∧
    (wittVectorTeichmuller u).RealZMODCondition (m + 1) w

def ArithmeticAllDegreesFormCondition_44 : Prop := PrimeSubfieldCondition_4 → PrimeSubmoduleSubfieldCondition_3

def PrimeNeZeroCondition_30 : Prop := PrimeNeZeroCondition_4 → PrimeNeZeroCondition_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (h : subgroupEquiv) (g s : stableGLModPow p m) (i E : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)), EquivSwapCondition s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomogeneousIdentity ι l.1) =
        isHomogeneousIdentity ι (g.1 l.1)) →
    moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) →
            (∀ x : W.M.F, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x) →
    h • isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E u) = isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (u.map fun l => (g.1 l.1, l.2)))

def PrimeNeZeroCondition_21 : Prop :=
  PrimeSubfieldCondition_2 → PrimeSubmoduleSubfieldCondition_3 → PrimeNeZeroCondition_30 → PrimeNeZeroCondition_4 → PrimeNeZeroCondition_45 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (O : WordSubmoduleSubfieldSubfieldRule X) (h : subgroupEquiv) (g s : stableGLModPow p m) (i : ℕ) (w : IsUnitRealZMODConditionCarrier p), EquivSwapCondition s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (basisVec l) i = 0 ∧ moveVar h (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) = isHomogeneousIdentity ι (g.1 (basisVec l))) →
    moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) →
            (∀ x : W.M.F, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x) →
    h • isHomogeneousInProof hφ (X.a s • O.pt w) = isHomogeneousInProof hφ (X.a s • O.pt (sumMvPolynomial g w))

def PrimeNeZeroCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense]
    (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : MatrixZModCondition W.M), X.Over {N | FinrankIdentityCondition 1 i N} y →
      ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.up →
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.totalDegreeIffEval → n.DifferentiableOnIccCondition (isHomogeneousInProof hφ y)

def PrimeNeZeroCondition_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (h : subgroupEquiv),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : MatrixZModCondition W.M) (x : W.M.F), h • n.up = n.up → h • n.totalDegreeIffEval = n.totalDegreeIffEval → n.DifferentiableOnIccCondition x → n.DifferentiableOnIccCondition (h • x)

def PrimeNeZeroCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense]
    (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : MatrixZModCondition W.M, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.up → ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.totalDegreeIffEval →
      n.DifferentiableOnIccCondition x ∧ n.DifferentiableOnIccCondition y) →
    (x ⊞₂ S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ⊞₂ S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)) =
      (y ⊞₂ S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ⊞₂ S.wittVectorLow (gam U) lam ι
          (aevalIdentity_2 (basisVec i : VectorModPow p m)) → x = y

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem valueEqZero_428 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem valueNeZero_173 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} {c : WittVectorSubfieldCarrier p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (valueEqZero_428 c e)

theorem limLam (signIdentity : PrimeSubfieldCondition_16) (linkInProof_10 : PrimeSubgroupZModCondition_3) (linkInProof_8 : PrimeSubgroupZModCondition_2) (fname : PrimeNeZeroCondition_16)
    (linkInProof_9 : PrimeNeZeroCondition_17) (linkInProof_6 : PrimeNeZeroCondition_45) (uniformMordellCountSharpEqRoot : PrimeSubmoduleSubfieldCondition_3) (linkInProof_5 : PrimeNeZeroCondition_30)
    (linkInProof_11 : PrimeNeZeroCondition_21)
    (hz : PrimeNeZeroCondition_4) (linkInProof_7 : PrimeNeZeroCondition_18) (linkInProof_13 : PrimeNeZeroCondition_29) (linkInProof_12 : PrimeNeZeroCondition_27) :
        LamSubfieldCondition := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh algebraMapInProof_147
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (basisVec l)).support))
  have hi0Impl : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hviImpl : v i = 0 := by
    by_contra hNeInProof
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNeInProof)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0 := fun l hl => by
    by_contra hNeInProof
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNeInProof⟩)))
  obtain ⟨s, hs⟩ := linkInProof_10 p m i
  obtain ⟨h0Impl, hu', hi', hsmulImpl⟩ := linkInProof_8 p m g v i h0 hg0 hgh hu
  obtain ⟨pMemIdeal, e1⟩ := signIdentity p m Ω κ X Λ s i v j hs h0 hviImpl hu hj
  obtain ⟨hOverIdentity, e2⟩ := signIdentity p m Ω κ X Λ s i (sumMvPolynomial g v) j hs h0Impl (hi' hgi) hu' hj
  have fixedFieldMemIcc := linkInProof_11 lim uniformMordellCountSharpEqRoot linkInProof_5 hz linkInProof_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWordSubmoduleSubfieldSubfieldRule h g s i
    ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) hs hi0Impl (valueEqZero_428 _ h0) (valueEqZero_428 _ hviImpl) hg0 hgh
    (fun l hl => ⟨hgi l (valueNeZero_173 hl), algebraMapInProof_147 l (valueNeZero_173 hl)⟩) hvar hfix
  rw [hsmulImpl] at fixedFieldMemIcc
  have hSubmoduleSubfieldEqInl : ModulesCondition (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) (m + 1 - j)) := .inl (submoduleFgSpanSingleton _ _)
  have hAevalIdentityEqInl : ModulesCondition (aevalIdentity_2 (basisVec i : VectorModPow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := linkInProof_9 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (isHomogeneousInProof hφ) e1
  replace e2 := congrArg (isHomogeneousInProof hφ) e2
  simp only [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity] at e1 e2
  rw [← isHomogeneousInProof, ← isHomogeneousInProof, ← isHomogeneousInProof, ← isHomogeneousInProof, link _ hSubmoduleSubfieldEqInl, link _ hAevalIdentityEqInl] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(linkInProof_13 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [fixedFieldMemIcc] at e1
  refine linkInProof_12 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n hupImpl hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (linkInProof_13 p W h).2 n _ (hfix _ hupImpl) (hfix _ hdn)
      (linkInProof_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n pMemIdeal hupImpl hdn)
  · exact linkInProof_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n hOverIdentity hupImpl hdn

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_16

variable {p : ℕ} {m : ℕ} {s : stableGLModPow p m} {i : ℕ}

theorem equivIdentity_20 (hs : EquivSwapCondition s i) (l : ℕ) : ResidueGeometry.column s l =
    ResidueGeometry.column 1 (Equiv.swap 0 i l) := by
  simp only [ResidueGeometry.column, hs l]
  rfl

theorem equivSwapApplyLeftEq (hs : EquivSwapCondition s i) : s.1 (basisVec 0) = basisVec i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem unfoldEquivEq_2 (hs : EquivSwapCondition s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equivIdentity_20 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equivIdentity_20 hs, Equiv.swap_apply_self]

theorem mulOneUnfold [Fact p.Prime] (hs : EquivSwapCondition s i) {N : subringInProof_5 p m} (h : FinrankIdentityCondition 1 0 N) :
    FinrankIdentityCondition 1 i (valuationStrictBound s N) := by
  have existsMatrixFull := h.valuationStrictBound s
  rw [mul_one] at existsMatrixFull
  unfold FinrankIdentityCondition at existsMatrixFull ⊢
  rw [unfoldEquivEq_2 hs, equivIdentity_20 hs, Equiv.swap_apply_left] at existsMatrixFull
  exact existsMatrixFull

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem actIdentity_4 (g : stableGLModPow p m) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (x : Ω.F) :
    isHomogeneousInProof h (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp h) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem overInProof_12 (hs : EquivSwapCondition s i) {y : Ω.F} (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) :
    X.Over {N | FinrankIdentityCondition 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [actIdentity_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actIdentity_4, X.zModSubfieldEq s (FinrankIdentityCondition.inlInr_11 hN)]
  exact hn _ (mulOneUnfold hs hN)

end PrimeSubfieldCondition_16

open PrimeSubfieldCondition_16 in
theorem fixLine : PrimeSubfieldCondition_16 := by
  intro p _ m Ω κ X Λ s i v j hs hv0Impl hviImpl hvImpl hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0Impl hviImpl hvImpl hj hs
  refine ⟨fix ▸ overInProof_12 hs (Λ.overLine v j hv0Impl hvImpl hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.cNePow v j hv0Impl hvImpl hj)
  simp only [subgroupInProof_17.boxIdentity] at law
  rwa [fix, X.zModSubfieldEq s (.inl (submoduleFgSpanSingleton (basisVec 0) (m + 1 - j))),
    X.zModSubfieldEq s (.inl (Submodule.fg_span_singleton (basisVec 0 : VectorModPow p m))), spanIdentityImageSingletonEq, spanIdentity_21,
        Set.image_singleton,
    equivSwapApplyLeftEq hs] at law

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimeSubgroupZModCondition_3

def submoduleSubfieldZMod_5 (p m i : ℕ) : VectorModPow p m ≃ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem equivIdentity_19 (p m i l : ℕ) : submoduleSubfieldZMod_5 p m i (basisVec l) = basisVec (Equiv.swap 0 i l) := by
  simp [submoduleSubfieldZMod_5, basisVec]

theorem subgroupZModMembership_2 (p m i : ℕ) : submoduleSubfieldZMod_5 p m i ∈ stableGLModPow p m := by
  show ∀ᶠ n in atTop, submoduleSubfieldZMod_5 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := equivIdentity_19 p m i n
  simpa [basisVec, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end PrimeSubgroupZModCondition_3

open PrimeSubgroupZModCondition_3 in
theorem equivIdentity_8 : PrimeSubgroupZModCondition_3 := fun p _ m i =>
  ⟨⟨submoduleSubfieldZMod_5 p m i, subgroupZModMembership_2 p m i⟩, fun l => equivIdentity_19 p m i l⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace PrimeNeZeroCondition_16

theorem atTopIdentity (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset MixedAlphabetIndex) :
    ∃ i ∉ L, elimBind p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => elimBind p m ι l) ⁻¹' (I : Set MixedAlphabetIndex)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (RenamingSupportSingleSubsetTheory.iffBoth.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem locEqZ_3 {Γ : Type} {h : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (J : Set MixedAlphabetIndex)) : moveVar h Z = Z := by
  have symm := (ILeSqrtOfSqLeTheory.iffRenaming.1 (RenamingMemFinsetImageTheory.renamingInProof_2 hI)).1
  refine funext fun ω => hZImpl fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end PrimeNeZeroCondition_16

open PrimeNeZeroCondition_16 in
theorem disjointElimBind_2 : PrimeNeZeroCondition_16 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hRangeEqMemInsertOfMem⟩ := atTopIdentity p m ι L I
  have hd : Disjoint {elimBind p m ι i} I := Finset.disjoint_singleton_left.2 hRangeEqMemInsertOfMem
  refine ⟨i, hiL, locEqZ_3 hI hd (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem gamIdentity_26 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : PrimePowerFiltrationSystem D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) (h : subgroupEquiv) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a j) = S.G (gam U) (m + 1) j (moveVar h (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a j), S.wittVectorEqAdd ok.pf ha hj, (S.eqvReflSubmoduleMatrix ok.pf hj).eqv h _ (lowDependsOn ha)]

theorem lamHa : PrimeNeZeroCondition_45 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hvImpl
  rw [gamIdentity_26 S ok ι h ha hj, hvImpl]
  exact ((one_smul _ _).symm.trans (gamIdentity_26 S ok ι 1 ha' hj)).symm

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end
