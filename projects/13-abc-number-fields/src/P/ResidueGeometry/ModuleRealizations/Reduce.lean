import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldZMod
import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldSubfield
import P.ResidueGeometry.ModuleRealizations.Epsilon
import P.Framework.PrimePowerFiltrations.EquivariantRules.NatAbs

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubgroupZModCondition_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppIdentity_41 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) :
    sumMvPolynomial g v = Finsupp.linearCombination (WittVectorSubfieldCarrier p) (fun l => mvPolynomialInProof_30 (g.1 (basisVec l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem valueEqZero_385 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0) : sumMvPolynomial g v i = 0 := by
  unfold sumMvPolynomial
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvPolynomialInProof_30, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem valueEqZero_338 {a : VectorModPow p m} (ha : a ∈ PrimePowerModules.hyp (1 : stableGLModPow p m) 0) : a 0 = 0 := by
  have hle : PrimePowerModules.hyp (1 : stableGLModPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zModSubfield (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

def existsPresheafStalk : IsUnitRealZMODConditionCarrier p →+ (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).toAddMonoidHom

def reduce (g : stableGLModPow p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVec l)).mapRange (zModSubfield p m) (map_zero _)

theorem wittVectorIdentity_73 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittVectorSubfieldCarrier p)) = zModSubfield p m x := by
  rw [map_natCast, zModSubfield, ZMod.castHom_apply, ZMod.natCast_val]

theorem mvPolynomialEqWittVector_3 (x : WittVectorSubfieldCarrier p) (a : VectorModPow p m) :
    existsPresheafStalk (x • mvPolynomialInProof_30 a) = WittVector.constantCoeff x • a.mapRange (zModSubfield p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittVectorSubfieldCarrier p)) =
      WittVector.constantCoeff x * zModSubfield p m (a i)
  rw [map_mul, wittVectorIdentity_73]

theorem reduceIdentity_2 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) : existsPresheafStalk (sumMvPolynomial g v) =
    reduce g (existsPresheafStalk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsuppIdentity_41]
  | add v w hvImpl hw =>
    rw [finsuppIdentity_41, map_add, ← finsuppIdentity_41,
      ← finsuppIdentity_41, map_add, hvImpl, hw, map_add, map_add]
  | single l x =>
    rw [sumMvPolynomial, Finsupp.sum_single_index (by rw [zero_smul]), mvPolynomialEqWittVector_3]
    simp [existsPresheafStalk, reduce, Finsupp.linearCombination_single]

theorem reduceEqMapRange (g : stableGLModPow p m) (a : VectorModPow p m) :
    reduce g (a.mapRange (zModSubfield p m) (map_zero _)) =
        (g.1 a).mapRange (zModSubfield p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : VectorModPow p m) = r • basisVec l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp

theorem injectiveReduce (g : stableGLModPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (basisVec l)) = basisVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) =
        b • (g.1 (basisVec l)).mapRange (zModSubfield p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduceEqMapRange, hback, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnitIffWittVector (x : WittVectorSubfieldCarrier p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem dFunLikeCongrFun (g : stableGLModPow p m) {v : IsUnitRealZMODConditionCarrier p} (hvImpl : v.IsUnitRealZMODConditionCondition) :
    (sumMvPolynomial g v).IsUnitRealZMODConditionCondition := by
  obtain ⟨l, hl⟩ := hvImpl
  have hNeInProof : existsPresheafStalk v ≠ 0 := fun h =>
    (isUnitIffWittVector _).1 hl (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  have hne' : existsPresheafStalk (sumMvPolynomial g v) ≠ 0 := by
    rw [reduceIdentity_2]
    exact fun h => hNeInProof (injectiveReduce g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnitIffWittVector _).2 (by simpa [existsPresheafStalk] using hi)⟩

end PrimeSubgroupZModCondition_2

open PrimeSubgroupZModCondition_2 in
theorem submoduleSubfieldSubgroupZMod : PrimeSubgroupZModCondition_2 := by
  intro p _ m g v i hv0Impl _ algebraMapInProof_147 hvImpl
  refine ⟨valueEqZero_385 g v 0 fun l hl => ?_, dFunLikeCongrFun g hvImpl,
    valueEqZero_385 g v i, fun c => ?_⟩
  · have hAlgebraMapNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hv0Impl
    have hmem : basisVec l ∈ PrimePowerModules.hyp (1 : stableGLModPow p m) 0 := Submodule.subset_span ⟨l, hAlgebraMapNeZero, rfl⟩
    refine valueEqZero_338 ?_
    rw [← algebraMapInProof_147]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsuppIdentity_41, map_smul]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_17
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gamIdentity_27 (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k) = S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton _ k), S.wittVectorEqAdd ok.pf submoduleSubfield_7 hk]

theorem elimBindGam (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) := by
  rw [gamIdentity_27 S ok ι i hk]
  exact ((S.eqvReflSubmoduleMatrix ok.pf hk).eqv.aevalEqU submoduleZModSubmoduleSubfield).renamingZIdentity (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))

end PrimeNeZeroCondition_17

theorem lamAevalIdentity : PrimeNeZeroCondition_17 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨PrimeNeZeroCondition_17.elimBindGam S ok ι i hk, ?_⟩
  rw [aevalIdentity_2, ← addEqSpan]
  exact PrimeNeZeroCondition_17.elimBindGam S ok ι i le_rfl

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow basisVec)

namespace ArithmeticAllDegreesFormCondition_44

theorem finsuppIdentity_51 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : VectorModPow p m) = a • basisVec k := by
  simp [basisVec, Finsupp.smul_single]

end ArithmeticAllDegreesFormCondition_44

open ArithmeticAllDegreesFormCondition_16 ArithmeticAllDegreesFormCondition_44 in
theorem supportToList : ArithmeticAllDegreesFormCondition_44 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submoduleSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submoduleSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsuppIdentity_51 l _⟩
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_21

open ArithmeticAllDegreesFormCondition_15

theorem subfieldGe {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} (h : subgroupEquiv) {x y : W.M.F} {c : ℝ}
    (hn : CondSuccCondition x y c) : CondSuccCondition (h • x) (h • y) c :=
  (isHomogeneousIff (W.rank_act h)).2 hn

theorem submoduleSubfield_27 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : subgroupEquiv} {g : stableGLModPow p m} {i k c : ℕ}
    {w : IsUnitRealZMODConditionCarrier p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (basisVec k) i = 0)
    (zMod_270 : moveVar h (isHomogeneousIdentity ι (basisVec k : VectorModPow p m)) = isHomogeneousIdentity ι (g.1 (basisVec k))) :
    let a : VectorModPow p m := (p : ZMod (p ^ (m + 1))) ^ c • basisVec k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ moveVar h (isHomogeneousIdentity ι a) = isHomogeneousIdentity ι (g.1 a) := by
  intro a
  have hk0Impl : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0Impl), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact valueEqZero_152 hH (off 0 (Ne.symm hk0Impl))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, isHomogeneousIdentity, ResidueGeometry.mulEqMvPolynomial]
    funext ω
    have e := congrFun zMod_270 ω
    simp only [moveVar, Function.comp_apply, isHomogeneousIdentity] at e ⊢
    rw [e]

end PrimeNeZeroCondition_21

open PrimeNeZeroCondition_21 ArithmeticAllDegreesFormCondition_15 in
theorem limLam_2 : PrimeNeZeroCondition_21 := by
  intro lim uniformMordellCountSharpEqRoot linkInProof_5 hz linkInProof_6 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0Impl
      hw0 hwi hg0 hH
    algebraMapInProof_147 hvar hfix
  obtain ⟨u, hu, huw⟩ := uniformMordellCountSharpEqRoot p m w
  have encodeBound : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      moveVar h (isHomogeneousIdentity ι l.1) = isHomogeneousIdentity ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact submoduleSubfield_27 hw0 hwi hk hH (algebraMapInProof_147 k hk).1 (algebraMapInProof_147 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hCoeffEqHu : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (encodeBound y hy).2.2.1
  have hc' : (wittVectorTeichmuller u').RealZMODCondition (m + 1) (sumMvPolynomial g w) :=
    realZMODConditionV (realZMODCondition (realZMODConditionGt g u)) (realZMODCondition_2 g huw)
  have step : ∀ E, h • isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u)) =
      isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u')) :=
    fun E => by
      have e := linkInProof_5 hz linkInProof_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (submoduleSubfieldSubfield E u) hs hi0Impl
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact encodeBound y hy) hvar hfix
      rw [e]
      simp [u', submoduleSubfieldSubfield, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (encodeBound l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumMvPolynomial g w) hCoeffEqHu hc'
  have t₁ : AtTopCondition_2 p (fun E => isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u')))
      (h • isHomogeneousInProof hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact subfieldGe h ((isHomogeneousIff hφ).2 (hE.smul _))⟩
  have t₂ : AtTopCondition_2 p (fun E => isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u')))
      (isHomogeneousInProof hφ (X.a s • O.pt (sumMvPolynomial g w))) :=
    ⟨c₂, h₂.mono fun E hE => (isHomogeneousIff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_18
open ResidueGeometry
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]

private theorem prodIdentityStep {I : Finset MixedAlphabetIndex} {x x' : W.M.F} (h : L2Filtration.IsOpposite x x') (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') {U : W.M.Sub Unit} (hU : U ∈ subInProof_66 W I) : L2Filtration.PairingsCancelAt x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, RenamingDisjointCondition I y → ∀ a, FiniteMassSubmoduleSystem.rank (U ⊓ y.step a) =
      FiniteMassSubmoduleSystem.rank U * FiniteMassSubmoduleSystem.rank (y.step a) := fun hy a => by
    have := stepWord hU (hy.existsMvPolynomialAeval hd.symm a)
    rwa [SubmoduleSystem.Sub.nIdentity, inf_comm, mul_comm] at this
  rw [L2Filtration.PairingsCancelAt, matrixEqMul_18 (indep hx), matrixEqMul_18 (indep hx'), h.eNNRealLeBall]
  ring

private theorem submoduleSize_5 {I : Finset MixedAlphabetIndex} {x x' : W.M.F} (h : L2Filtration.IsOpposite x x') (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') {S : W.M.Sub Unit} (hS : StepIntegrableCondition_2 W I S) : L2Filtration.PairingsCancelAt x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      L2Filtration.PairingsCancelAt x x' U ↔ L2Filtration.PairingsCancelAt (x.shift (-x.firstMoment)) (x'.shift (-(-x.firstMoment))) U :=
          fun {U} => by
    rw [L2Filtration.PairingsCancelAt, L2Filtration.PairingsCancelAt, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_26]
    constructor <;> intro e <;> linarith
  have mass : totalRank (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FiniteMassSubmoduleSystem.subIffClosureSubset (h.natAbsInProof _) ?_
      (fun U hU => shift.1 (prodIdentityStep h hx hx' hU)) hS)
  rw [L2Filtration.natAbsEqAdd, mass]
  ring

end PrimeNeZeroCondition_18

theorem lamInlInr : PrimeNeZeroCondition_18 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up totalDegreeIffEval
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.inlInr_11]
  obtain ⟨d, on⟩ := S.existsElimInrLam ok hN
  exact fun t => PrimeNeZeroCondition_18.submoduleSize_5 n.topInProof up totalDegreeIffEval (on.existsMvPolynomialAeval disjointElimBind t)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

theorem topInProof_14 : PrimeNeZeroCondition_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GaussianGeometry.subgroupEquivNatAbsEq_2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBoundZeroLeOneLe := FiniteMassSubmoduleSystem.coneInProof_4 _ (W.rank_act h Unit) n.topInProof hx
  change L2Filtration.PairingsCancelOnSteps (h • n.up) (h • n.totalDegreeIffEval) (h • x) at comapBoundZeroLeOneLe
  rwa [hu, hd] at comapBoundZeroLeOneLe

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel)

namespace PrimeNeZeroCondition_27

theorem xEqY_2 {L : Type} [CompleteRankLattice L] {x y : L2Filtration L} (h : CondSuccCondition x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end PrimeNeZeroCondition_27

theorem lamComapBound : PrimeNeZeroCondition_27 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk comapBound h
  obtain ⟨o₁, hValueEqZero_2, -, hBoxIdentity, hLeRefl⟩ := S.submoduleSubfieldBound (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, stepInProof_3, -, hLamIdentity_9, -⟩ := S.submoduleSubfieldBound (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) j) =
      S.G (gam U) (m + 1) j (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) :=
    fun j hj => (S.lamEqWittVector (submoduleFgSpanSingleton _ _)).trans (S.wittVectorEqAdd ok.pf submoduleSubfield_7 hj)
  have hEqvReflIdentity : ∀ j ≤ m + 1, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i}
      (S.G (gam U) (m + 1) j (isHomogeneousIdentity ι (basisVec i : VectorModPow p m))) := by
    intro j hj
    have := ((S.eqvReflSubmoduleMatrix ok.pf hj).eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := i))).on elimBindSubmoduleSubfield.ge
    simpa [ResidueGeometry.FamElimInrDepNilData.subringInProof_3, ResidueGeometry.FamElimInrDepNilData.cardLeMul] using this
  have top : S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)) =
      S.G (gam U) (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) :=
    (congrArg _ (addEqSpan _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : MatrixZModCondition W.M := ⟨_, o₁, hValueEqZero_2⟩
  let n₂ : MatrixZModCondition W.M := ⟨_, o₂, stepInProof_3⟩
  obtain ⟨x₁, y₁⟩ := comapBound n₁ (hEqvReflIdentity _ le_rfl) hBoxIdentity
  obtain ⟨x₂, y₂⟩ := comapBound n₂ (hEqvReflIdentity _ hk) hLamIdentity_9
  have base : CondSuccCondition (x ⊞₂ S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1)
      (isHomogeneousIdentity ι (basisVec i)))
      (y ⊞₂ S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1)
          (isHomogeneousIdentity ι (basisVec i))) 0 := by
    rw [h]
    exact CondSuccCondition.reflImpl _ le_rfl
  have liftBound := CondSuccCondition.equivEqZero hValueEqZero_2 (hValueEqZero_2.stepInProof x₁ (hLeRefl k hk))
      (hValueEqZero_2.stepInProof y₁ (hLeRefl k hk)) base
  exact PrimeNeZeroCondition_27.xEqY_2 (liftBound.equivEqZero stepInProof_3 x₂ y₂)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end
