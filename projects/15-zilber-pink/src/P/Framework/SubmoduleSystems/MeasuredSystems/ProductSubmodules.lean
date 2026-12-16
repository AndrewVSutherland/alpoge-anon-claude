module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import P.Framework.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section MonotoneColCondition
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def detNeZero_2 (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem arithmeticActionIdentity_82 {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ detNeZero_2 ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem submoduleMemInfGt {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    detNeZero_2 ι P ⊓ detNeZero_2 ι Q = detNeZero_2 ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, arithmeticActionIdentity_82, forall_and]

private theorem leAntisymmSupLeGt_2 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    detNeZero_2 ι P ⊔ detNeZero_2 ι Q = detNeZero_2 ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (arithmeticActionIdentity_82.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, arithmeticActionIdentity_82.2 hy, fun k i => z i k, arithmeticActionIdentity_82.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem arithmeticActionIdentity_141 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (detNeZero_2 ι P).map (arithmeticAction (∀ i, V i) t) = detNeZero_2 κ fun i => (P i).map (arithmeticAction (V i) t) := by
  ext x
  simp only [Submodule.mem_map, arithmeticActionIdentity_82]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (CompLeftFromRowsTheory.arithmeticActionIdentity_23 t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (CompLeftFromRowsTheory.arithmeticActionIdentity_23 t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem comapIdentity_44 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (detNeZero_2 κ P).comap (arithmeticAction (∀ i, V i) t) = detNeZero_2 ι fun i => (P i).comap (arithmeticAction (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, arithmeticActionIdentity_82]
  exact forall_congr' fun i => by rw [CompLeftFromRowsTheory.arithmeticActionIdentity_23]
end MonotoneColCondition

theorem subGt_22 {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleBotMemInfMemBotMemData R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = detNeZero_2 ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans arithmeticActionIdentity_82.symm,
      fun h x => h ▸ arithmeticActionIdentity_82⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [arithmeticActionIdentity_82, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, submoduleMemInfGt _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, leAntisymmSupLeGt_2 _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, arithmeticActionIdentity_141 t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).comap t, comapIdentity_44 t _⟩
def productSubmodules {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleSystem.{u} R := subringLinearMap (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (subGt_22 M)
def submoduleQuotient_3 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem submoduleQuotientIffComap (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ submoduleQuotient_3 A B S ↔ x ∈ CompLeftFromRowsTheory.aevalEqZero_3 (CompLeftFromRowsTheory.toFunMapAdd_4 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem addMemSubmoduleQuotient (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ submoduleQuotient_3 A B S) (hy : y ∈ submoduleQuotient_3 A B S) : x + y ∈ submoduleQuotient_3 A B S :=
  (submoduleQuotientIffComap A B S).2 (add_mem ((submoduleQuotientIffComap A B S).1 hx) ((submoduleQuotientIffComap A B S).1 hy))
omit [Fintype κ] in
theorem zeroMemSubmoduleQuotient (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ submoduleQuotient_3 A B S := (submoduleQuotientIffComap A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem submoduleQuotientMembership (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ submoduleQuotient_3 A B S) : c • x ∈ submoduleQuotient_3 A B S :=
  (submoduleQuotientIffComap A B S).2 (Submodule.smul_mem _ c ((submoduleQuotientIffComap A B S).1 hx))
def submoduleInProof_129 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := submoduleQuotient_3 A B S
  add_mem' := addMemSubmoduleQuotient A B S
  zero_mem' := zeroMemSubmoduleQuotient A B S
  smul_mem' := submoduleQuotientMembership A B S
def Sub.mvPolynomialIffEval (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)
theorem Sub.subIff_7 {A : M.Sub κ} {x} : x ∈ (A.mvPolynomialIffEval ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.mvPolynomialIffEval, Sub.comapSubmoduleIff_2, Sub.submoduleSystemIff, Function.comp_apply, Prod.swap_prod_mk]
section appInProof_9
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem submoduleEqComap_2 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B S = CompLeftFromRowsTheory.aevalEqZero_3 (CompLeftFromRowsTheory.toFunMapAdd_4 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => submoduleQuotientIffComap A B S
omit [Fintype κ] in
private theorem surjectiveComap (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  CompLeftFromRowsTheory.surjectiveCompLeft (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem submoduleIff_46 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleInProof_129 A B S ≤ submoduleInProof_129 A B T ↔ S ≤ T := by
  rw [submoduleEqComap_2, submoduleEqComap_2]
  exact CompLeftFromRowsTheory.valuationLeOne_8 (CompLeftFromRowsTheory.injectiveInProof_69 _) (surjectiveComap A B ι)
omit [Fintype κ] in
private theorem submoduleIdentity_163 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S ⊓ T) = submoduleInProof_129 A B S ⊓ submoduleInProof_129 A B T := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.aboveIdentity_2 (CompLeftFromRowsTheory.injectiveInProof_69 _) S T
omit [Fintype κ] in
private theorem submoduleIdentity_121 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S ⊔ T) = submoduleInProof_129 A B S ⊔ submoduleInProof_129 A B T := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.aboveIdentity (surjectiveComap A B ι) S T
private theorem submoduleInProof_420 [Fintype ι] :
    submoduleInProof_129 A B (ι := ι) ⊤ = (A.mvPolynomialIffEval ι).1 :=
  SetLike.ext fun _ => (Sub.subIff_7.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem submoduleInProof_386 [Fintype ι] (hBA : B ≤ A) :
    submoduleInProof_129 A B (ι := ι) ⊥ = (B.mvPolynomialIffEval ι).1 :=
  SetLike.ext fun _ => (Sub.subIff_7.trans ⟨fun h => ⟨fun i => Sub.iffIffConst.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem submoduleIdentity_110 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S.map (arithmeticAction _ t)) =
      (submoduleInProof_129 A B S).map (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        submoduleInProof_129 A B ⊥ := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.subIdentity_7 (surjectiveComap A B ι) (CompLeftFromRowsTheory.arithmeticActionEqCompLeft _ t)
    (CompLeftFromRowsTheory.arithmeticActionIdentity_58 A.1 t) S
open Classical in
private theorem submoduleIdentity_153 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S.comap (arithmeticAction _ t)) =
      (submoduleInProof_129 A B S).comap (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        submoduleInProof_129 A B ⊤ := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.comapIdentity_8 (CompLeftFromRowsTheory.injectiveInProof_69 _) (CompLeftFromRowsTheory.arithmeticActionEqCompLeft _ t)
    (CompLeftFromRowsTheory.arithmeticActionIdentity_58 A.1 t) S
omit [Fintype κ] in
private theorem submoduleIdentity_116 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleInProof_129 A B S = X ⊓ submoduleInProof_129 A B ⊤ ⊔ submoduleInProof_129 A B ⊥ := by
  refine ⟨(X.comap (CompLeftFromRowsTheory.toFunMapAdd_4 A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.comapEqBot X
end appInProof_9
theorem comapGtSubmodule (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleBotMemInfMemBotMemData R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleInProof_129 A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      submoduleInProof_129 A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => submoduleInProof_386 A B (ι := ι) hBA ▸ (B.mvPolynomialIffEval ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, submoduleIdentity_163] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, submoduleIdentity_121] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, submoduleIdentity_110] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, submoduleIdentity_153, submoduleInProof_420 A B] using
      M.inf_mem (M.comap_mem _ hS) (A.mvPolynomialIffEval _).2
def sNeMass (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleSystem.{u} R :=
  subringLinearMap (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleInProof_129 A B S ∈ M.D (ι × κ)}) (comapGtSubmodule A B hBA)
def productSubmodulesSub {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (productSubmodules M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section appInProof_8
variable {I : Type} {N : I → SubmoduleSystem.{u} R}
omit [Fintype ι] in
theorem iffSubmoduleMemIInf_2 {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (productSubmodulesSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := arithmeticActionIdentity_82
omit [Fintype ι] in
private theorem subIff_44 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (productSubmodulesSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => iffSubmoduleMemIInf_2.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def subInProof_52 (A : (productSubmodules N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem aIdentity_11 (A : (productSubmodules N).Sub ι) : productSubmodulesSub (subInProof_52 A) = A :=
  Sub.ext fun x => iffSubmoduleMemIInf_2.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem bijectiveSub : Function.Bijective (productSubmodulesSub : (∀ i, (N i).Sub ι) → (productSubmodules N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (subIff_44 i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, aIdentity_11 A⟩⟩
theorem iffSubIffSub {S T : ∀ i, (N i).Sub ι} : productSubmodulesSub S ≤ productSubmodulesSub T ↔ S ≤ T :=
  ⟨fun h i => Sub.iffIffConst.2 fun x hx =>
    (subIff_44 i x).elim fun _ hy => (hy T).1 (Sub.iffIffConst.1 h ((hy S).2 hx)),
    fun h => Sub.iffIffConst.2 fun _ hy => iffSubmoduleMemIInf_2.2 fun i => Sub.iffIffConst.1 (h i) (iffSubmoduleMemIInf_2.1 hy i)⟩
private def subSubmoduleSystem_2 : (∀ i, (N i).Sub ι) ≃o (productSubmodules N).Sub ι :=
  ⟨Equiv.ofBijective productSubmodulesSub bijectiveSub, iffSubIffSub⟩
theorem mapInfSubEq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊓ T) = productSubmodulesSub S ⊓ productSubmodulesSub T :=
  subSubmoduleSystem_2.map_inf S T
theorem mapSupSubEq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊔ T) = productSubmodulesSub S ⊔ productSubmodulesSub T :=
  subSubmoduleSystem_2.map_sup S T
theorem subEqTop_8 : productSubmodulesSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := subSubmoduleSystem_2.map_top
theorem subEqBot_11 : productSubmodulesSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := subSubmoduleSystem_2.map_bot
theorem subTheoreGt (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    productSubmodulesSub (fun i => (S i).map t) = (productSubmodulesSub S).map t :=
  Subtype.ext (arithmeticActionIdentity_141 t fun i => (S i).1).symm
theorem comapSubmoduleIdentity_9 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    productSubmodulesSub (fun i => (S i).comap t) = (productSubmodulesSub S).comap t :=
  Subtype.ext (comapIdentity_44 t fun i => (S i).1).symm
omit [Fintype ι] in
theorem sIdentity_10 (S : ∀ i, (N i).Sub ι) : subInProof_52 (productSubmodulesSub S) = S :=
  bijectiveSub.1 (aIdentity_11 _)
def Hom.productSubmodules_2 (φ : ∀ i, M.Hom (N i)) : M.Hom (productSubmodules N) where
  app ι _ :=
    { toFun A := productSubmodulesSub fun i => (φ i).app ι A
      map_sup' A B := (congrArg productSubmodulesSub (funext fun _ => map_sup _ A B)).trans (mapSupSubEq _ _)
      map_inf' A B := (congrArg productSubmodulesSub (funext fun _ => map_inf _ A B)).trans (mapInfSubEq _ _)
      map_top' := (congrArg productSubmodulesSub (funext fun _ => map_top _)).trans subEqTop_8
      map_bot' := (congrArg productSubmodulesSub (funext fun _ => map_bot _)).trans subEqBot_11 }
  app_map t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_map t A)).trans (subTheoreGt t _)
  app_comap t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_comap t A)).trans (comapSubmoduleIdentity_9 t _)
theorem Hom.productSubmodulesEqApp (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.productSubmodules_2 φ).app ι A = productSubmodulesSub fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem sIdentity_45 {A : (productSubmodules N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : productSubmodulesSub S = A) :
    subInProof_52 A = S := h ▸ sIdentity_10 S
private def boundedLatticeHomProductSubmodules (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((productSubmodules N).Sub ι) ((N i).Sub ι) where
  toFun A := subInProof_52 A i
  map_sup' A B := congrFun (sIdentity_45 (S := subInProof_52 A ⊔ subInProof_52 B)
    (by rw [mapSupSubEq, aIdentity_11, aIdentity_11])) i
  map_inf' A B := congrFun (sIdentity_45 (S := subInProof_52 A ⊓ subInProof_52 B)
    (by rw [mapInfSubEq, aIdentity_11, aIdentity_11])) i
  map_top' := congrFun (sIdentity_45 (S := ⊤) subEqTop_8) i
  map_bot' := congrFun (sIdentity_45 (S := ⊥) subEqBot_11) i
theorem appIdentity_19 (i : I) :
    ∃ φ : (productSubmodules N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (productSubmodulesSub S) = S i :=
  ⟨⟨fun ι _ => boundedLatticeHomProductSubmodules i ι,
    fun t A => congrFun (sIdentity_45 (S := fun i => (subInProof_52 A i).map t)
      (by rw [subTheoreGt, aIdentity_11])) i,
    fun t B => congrFun (sIdentity_45 (S := fun i => (subInProof_52 B i).comap t)
      (by rw [comapSubmoduleIdentity_9, aIdentity_11])) i⟩, fun _ _ S => congrFun (sIdentity_10 S) i⟩
end appInProof_8
section Matrix2g
variable {A B : M.Sub κ} {hBA : B ≤ A}
def subInProof_58 (S : (sNeMass A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleInProof_129 A B S.1, S.2⟩
theorem iffSubmoduleIffSub {S T : (sNeMass A B hBA).Sub ι} : subInProof_58 S ≤ subInProof_58 T ↔ S ≤ T :=
  Sub.iffIffConst.trans ((submoduleIff_46 A B).trans Sub.iffIffConst.symm)
theorem subtypeSubmoduleIdentityEq_2 (S T : (sNeMass A B hBA).Sub ι) : subInProof_58 (S ⊓ T) = subInProof_58 S ⊓ subInProof_58 T :=
  Subtype.ext (submoduleIdentity_163 A B S.1 T.1)
theorem subtypeSubmoduleIdentityEq_3 (S T : (sNeMass A B hBA).Sub ι) : subInProof_58 (S ⊔ T) = subInProof_58 S ⊔ subInProof_58 T :=
  Subtype.ext (submoduleIdentity_121 A B S.1 T.1)
theorem subIdentity_24 : subInProof_58 (⊤ : (sNeMass A B hBA).Sub ι) = A.mvPolynomialIffEval ι := Subtype.ext (submoduleInProof_420 A B)
theorem subIdentity_27 : subInProof_58 (⊥ : (sNeMass A B hBA).Sub ι) = B.mvPolynomialIffEval ι := Subtype.ext (submoduleInProof_386 A B hBA)
open Classical in
theorem matrixIdentity_187 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι) :
    subInProof_58 (S.map t) =
      (subInProof_58 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.mvPolynomialIffEval ι' :=
  Subtype.ext ((submoduleIdentity_110 A B t S.1).trans (congrArg (_ ⊔ ·) (submoduleInProof_386 A B hBA)))
open Classical in
theorem comapSubmoduleIdentity_22 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι') :
    subInProof_58 (S.comap t) =
      (subInProof_58 S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.mvPolynomialIffEval ι :=
  Subtype.ext ((submoduleIdentity_153 A B t S.1).trans (congrArg (_ ⊓ ·) (submoduleInProof_420 A B)))
theorem existsSub_9 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sNeMass A B hBA).Sub ι, subInProof_58 S = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι := by
  obtain ⟨S, hS⟩ := submoduleIdentity_116 A B X.1
  rw [submoduleInProof_420 A B, submoduleInProof_386 A B hBA] at hS
  exact ⟨⟨S, show submoduleInProof_129 A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι).2⟩,
    Subtype.ext hS⟩
def subInProof_67 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sNeMass A B hBA).Sub ι := (existsSub_9 hBA X).choose
theorem existsSubInjectiveEq (X : M.Sub (ι × κ)) : subInProof_58 (subInProof_67 hBA X) = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι :=
  (existsSub_9 hBA X).choose_spec
private theorem injectiveSub_2 : Function.Injective (subInProof_58 : (sNeMass A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (iffSubmoduleIffSub.1 h.le) (iffSubmoduleIffSub.1 h.ge)
theorem supLeSupRightInfLeInfRightLe {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : subInProof_67 hBA X ≤ subInProof_67 hBA Y :=
  iffSubmoduleIffSub.1 (by simpa only [existsSubInjectiveEq] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.appIdentity_24 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.mvPolynomialIffEval ι) = (φ.app κ A).mvPolynomialIffEval ι := by
  simp only [Sub.mvPolynomialIffEval, Hom.app_comap, Hom.appEqSub]
private theorem appIdentity_61 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (sNeMass A B hBA).Sub ι) :
    subInProof_58 (subInProof_67 h' (φ.app _ (subInProof_58 S))) = φ.app _ (subInProof_58 S) := by
  subst hA hB
  rw [existsSubInjectiveEq, ← Hom.appIdentity_24, ← Hom.appIdentity_24, ← subIdentity_24 (hBA := hBA),
    ← subIdentity_27 (hBA := hBA), inf_eq_left.2 (φ.mono (iffSubmoduleIffSub.2 le_top)),
    sup_eq_left.2 (φ.mono (iffSubmoduleIffSub.2 bot_le))]
private def boundedLatticeHomSub_5 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((sNeMass A B hBA).Sub ι) ((sNeMass A' B' h').Sub ι) where
  toFun S := subInProof_67 h' (φ.app _ (subInProof_58 S))
  map_sup' S T := injectiveSub_2 (by simp only [↓appIdentity_61 φ hA hB h', subtypeSubmoduleIdentityEq_3,
    Hom.appIdentity_3])
  map_inf' S T := injectiveSub_2 (by simp only [↓appIdentity_61 φ hA hB h', subtypeSubmoduleIdentityEq_2,
    Hom.appIdentity])
  map_top' := injectiveSub_2 (by simp only [↓appIdentity_61 φ hA hB h', subIdentity_24,
    Hom.appIdentity_24, hA])
  map_bot' := injectiveSub_2 (by simp only [↓appIdentity_61 φ hA hB h', subIdentity_27,
    Hom.appIdentity_24, hB])
private theorem appIdentity_63 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (sNeMass A B hBA).Sub ι) :
    subInProof_58 (boundedLatticeHomSub_5 φ hA hB h' ι S) = φ.app _ (subInProof_58 S) := appIdentity_61 φ hA hB h' S
private def subalgebraEnd_7 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (sNeMass A B hBA).Hom (sNeMass A' B' h') where
  app ι _ := boundedLatticeHomSub_5 φ hA hB h' ι
  app_map t S := injectiveSub_2 (by
    simp only [appIdentity_63, matrixIdentity_187, Hom.appIdentity_3, Hom.app_map, Hom.appIdentity_24, hB])
  app_comap t S := injectiveSub_2 (by
    simp only [appIdentity_63, comapSubmoduleIdentity_22, Hom.appIdentity, Hom.app_comap, Hom.appIdentity_24, hA])
theorem Hom.tagEqMul {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (sNeMass A B hBA).Hom (sNeMass A' B' h'),
      ∀ ι [Fintype ι] S, subInProof_58 (ψ.app ι S) = φ.app _ (subInProof_58 S) :=
  ⟨subalgebraEnd_7 φ hA hB h', fun _ _ S => appIdentity_61 φ hA hB h' S⟩
theorem Action.tagEqMul {G : Type} [Group G] (a : Action G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : Action G (sNeMass A B hBA),
      ∀ g ι [Fintype ι] S, subInProof_58 ((b.hom g).app ι S) = (a.hom g).app _ (subInProof_58 S) :=
  ⟨⟨fun g => subalgebraEnd_7 (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => injectiveSub_2 ((appIdentity_61 _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => injectiveSub_2 (by simp only [subalgebraEnd_7, appIdentity_63, a.mul])⟩,
    fun g _ _ S => appIdentity_61 (a.hom g) (hA g) (hB g) hBA S⟩
end Matrix2g
theorem Hom.appIdentity_40 {I : Type} {N N' : I → SubmoduleSystem.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (productSubmodules N).Hom (productSubmodules N'),
      ∀ ι [Fintype ι] S, Φ.app ι (productSubmodulesSub S) = productSubmodulesSub fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => appIdentity_19 (N := N) i
  exact ⟨Hom.productSubmodules_2 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.productSubmodulesEqApp, Hom.appIdentity_10, hp]⟩
end SubmoduleSystem

end ArithmeticProofFramework
