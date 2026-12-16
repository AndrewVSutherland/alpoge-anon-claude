module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
import P.Framework.SubmoduleSystems.FiniteMassSystems.SubRange

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
def genClosure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SubmoduleSystem.GeneratedBy 𝒰 ι B ∧ RealValuedLattice.rankDistance A B < ε}

private theorem submoduleSystem_5 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubmoduleSystem.SubBotInfAppData (M := M.toSubmoduleSystem) fun ι _ => M.genClosure 𝒰 ι :=
  submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰)

theorem subGt_33 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleBotMemInfMemBotMemData R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι} :=
  (submoduleSystem_5 M 𝒰).rangeGt
def submoduleSystem_21 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι})
    (subGt_33 M 𝒰)
theorem submoduleSystemGtRel_5 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_21 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  relGt (submoduleSystem_5 M 𝒰)
theorem submoduleSystemGtRel_7 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictSubRelRelMapData_2
    (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (submoduleSystemGtRel_5 M 𝒰)) :=
  subRel (submoduleSystem_5 M 𝒰) fun _ _ => (RealValuedLattice.sInclusionAntisymmEq _).subset
def gen (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap
  (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (submoduleSystemGtRel_5 M 𝒰))
  (submoduleSystemGtRel_7 M 𝒰)
def genInProof_3 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubmoduleSystem.Hom M.toSubmoduleSystem where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
section Gen
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem genInProof_4 : SubAppCondition (M.genInProof_3 𝒰) := coneSub fun _ _ _ _ => rfl
theorem aMembership_7 {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι :=
  RealValuedLattice.sInclusion_2 _ h
theorem rangeIdentity_31 : Set.range ((M.genInProof_3 𝒰).app ι) = M.genClosure 𝒰 ι := (submoduleSystem_5 M 𝒰).rangeIdentity_16
private theorem genEqU :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.genInProof_3 𝒰).app Unit ⁻¹' 𝒰, (M.genInProof_3 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := rangeIdentity_31.symm.subset (aMembership_7 (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem genEqUniv_2 : (M.gen 𝒰).genClosure ((M.genInProof_3 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := rangeIdentity_31.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.genInProof_3 𝒰).powIdentity_17 genEqU hB
  exact ⟨B', hB', by rwa [← genInProof_4.inrLeCard]⟩
theorem genClosure.nontrivialTensorProduct : RealValuedLattice.isAlgClosedIsLocalRing (M.genClosure 𝒰 ι) ⊆ M.genClosure 𝒰 ι := (RealValuedLattice.sInclusionAntisymmEq _).subset

theorem genClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.genClosure 𝒱 Unit) : M.genClosure 𝒰 ι ⊆ M.genClosure 𝒱 ι :=
  fun _ hA => genClosure.nontrivialTensorProduct fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (submoduleSystem_5 M 𝒱).aMembership_15 h hB, hd⟩
theorem genClosure.eNNRealIdentity {N : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.genClosure 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.genClosure 𝒰 ι) : φ.app ι A ∈ N.genClosure 𝒱 ι := by
  refine genClosure.nontrivialTensorProduct fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (submoduleSystem_5 N 𝒱).aMembership_15 (Set.image_subset_iff.2 h)
    (φ.matrixNeNatAbs (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.inrLeCard]⟩
theorem genClosure.appIdentity_13 {N : FiniteMassSubmoduleSystem.{u} R} {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.genClosure 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := RealValuedLattice.relBound_4 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.inrLeCard, φ.appIdentity_15 h hB, hψ.inrLeCard, RealValuedLattice.supCommInfCommEq B A] at this
  linarith
theorem rangeEqStep :
    Set.range (mapFiltration (M.genInProof_3 𝒰) (genInProof_4 Unit)) = {y | ∀ a, y.step a ∈ M.genClosure 𝒰 Unit} := by
  have hk : SubAppCondition (M.genInProof_3 𝒰) := genInProof_4
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact rangeIdentity_31.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (SubmoduleSystem.SubBotInfAppData.ringHomIffBind (C := fun ι _ => M.genClosure 𝒰 ι) (y.step a)).2 (hy a)⟩
  have hvImpl : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [subCardEq, subCardEq, ← hk Unit (s a)]; rfl
  refine ⟨L2Filtration.ofIsL2Filtration s
    { anti := fun a b hab => hk.valuationIffComap.1 (y.anti hab)
      left := fun a => hk.injectiveAlgebraMap (by simp only [hk.appIdentity_17]; exact y.left a)
      top := hk.injectiveAlgebraMap (by rw [hk.appIdentity_7, SubmoduleSystem.Hom.appEqTop]; exact y.top)
      bot := hk.injectiveAlgebraMap (by rw [hk.appIdentity_17, SubmoduleSystem.Hom.appEqBot]; exact y.bot)
      integrableOn_Ioi_mul_val := by simpa only [hvImpl] using y.integrableOn_Ioi_mul_val
      integrableOn_Iio_mul_sub_val := by simpa only [hvImpl, matrixEqRange, hk.eNNRealLeMetric] using y.integrableOn_Iio_mul_sub_val }, rfl⟩
theorem ClosedAppSubAppData.appIdentity_2 {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.genClosure 𝒰 Unit) :
    ∃ b : ClosedAppSubAppData G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.genInProof_3 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.genInProof_3 𝒰).app ι A) := by
  have hk : SubAppCondition (M.genInProof_3 𝒰) := genInProof_4
  let φ : G → (M.gen 𝒰).toSubmoduleSystem.Hom (M.gen 𝒰).toSubmoduleSystem := fun g =>
    (submoduleSystem_5 M 𝒰).lift ((a.hom g).comp (M.genInProof_3 𝒰)) fun ι _ A =>
      genClosure.eNNRealIdentity (a.coneStep g) (h g) (rangeIdentity_31.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.genInProof_3 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.genInProof_3 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.injectiveAlgebraMap (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.injectiveAlgebraMap (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.logLeNatAbs, hk]⟩, hφ⟩
end Gen
theorem toRingHomEqAlgebraMap {T : Type} (M N : FiniteMassSubmoduleSystem.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) =
      rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), rank (M := N) (φ.app ι A) = rank A :=
  subRange hU hV h hgen
theorem submoduleSystemAppIdentityEq {M N : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  SubmoduleSystem.Hom.ext fun ι _ A => genClosure.appIdentity_13 hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem subEqApp {T G : Type} [Group G] [MulAction G T] (M : FiniteMassSubmoduleSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ U)) =
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : ClosedAppSubAppData G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have hgen' : ∀ (ι : Type) [Fintype ι],
      M.genClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      genClosure.mono (by rintro _ ⟨j, rfl⟩; exact aMembership_7 (.gen ⟨some j, rfl⟩))
  choose φ hUMembership_3 algebraMapCoordBlowupChartRing using fun g : G =>
    toRingHomEqAlgebraMap M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl hgen'
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hUMembership_3 g (some j)
  have e1 : φ 1 = SubmoduleSystem.Hom.idImpl M.toSubmoduleSystem := submoduleSystemAppIdentityEq hgen (algebraMapCoordBlowupChartRing 1) (SubAppCondition.idImpl M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, SubmoduleSystem.Hom.appEqA])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    submoduleSystemAppIdentityEq hgen (algebraMapCoordBlowupChartRing _) (SubAppCondition.comp (algebraMapCoordBlowupChartRing g') (algebraMapCoordBlowupChartRing g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, SubmoduleSystem.Hom.appIdentity_10, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, SubmoduleSystem.Hom.appEqA], fun g g' ι _ A => by
    rw [em, SubmoduleSystem.Hom.appIdentity_10]⟩, algebraMapCoordBlowupChartRing⟩, hU⟩
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
