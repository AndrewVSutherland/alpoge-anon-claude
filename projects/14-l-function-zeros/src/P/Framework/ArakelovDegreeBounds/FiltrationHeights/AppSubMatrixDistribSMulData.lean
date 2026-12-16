module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem arithmeticActionEqAlgebraMap {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (t.map (algebraMap R S)) x = arithmeticAction W t x := by
  ext k; simp [arithmeticActionEqSum, algebraMap_smul]

section Over
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s))

private def subalgebraEnd_11 (s : S) : M.toSubmoduleSystem.subalgebraEnd := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem submoduleSystemEqArithmeticAction {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h)) x = arithmeticAction M.W t x := by
  ext k; simp [SubmoduleSystem.sumIdentity_15, arithmeticActionEqSum, subalgebraEnd_11]
private theorem restrict_mapImpl {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (arithmeticAction M.W t)).restrictScalars R =
      (A.restrictScalars R).map (SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h))) := by
  ext y; simp [Submodule.mem_map, submoduleSystemEqArithmeticAction]
private theorem comapEqRestrictScalars_3 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (arithmeticAction M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h))) := by
  ext y; simp [submoduleSystemEqArithmeticAction]
include h in
theorem restrictScalarsGt : SubmoduleBotMemInfMemBotMemData S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (restrict_mapImpl M h t A).symm ▸ SubmoduleSystem.memInrIffMem _ ⟨_, hA⟩
  aMemComap t B hB :=
    show _ ∈ M.D _ from (comapEqRestrictScalars_3 M h t B).symm ▸ SubmoduleSystem.comapMembership_2 _ ⟨_, hB⟩

def submoduleSystem_23 : SubmoduleSystem.{u} S := SubmoduleSystem.subringLinearMap M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (restrictScalarsGt M h)
def subInProof_135 {ι : Type} (A : (submoduleSystem_23 M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem subtypeSubmoduleEq_4 {ι : Type} [Fintype ι] (A B : (submoduleSystem_23 M h).Sub ι) :
    subInProof_135 M h (A ⊔ B) = subInProof_135 M h A ⊔ subInProof_135 M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem subalgebraEndIdentity_4 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (submoduleSystem_23 M h).Sub ι) :
    subInProof_135 M h (A.map t) = (subInProof_135 M h A).subInProof_34 (t.map (subalgebraEnd_11 M h)) :=
  Subtype.ext (restrict_mapImpl M h t A.1)
private theorem comapSubmoduleEqSubalgebraEnd {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (submoduleSystem_23 M h).Sub κ) :
    subInProof_135 M h (B.comap t) = (subInProof_135 M h B).subInProof_53 (t.map (subalgebraEnd_11 M h)) :=
  Subtype.ext (comapEqRestrictScalars_3 M h t B.1)

theorem submoduleSystemGtRel_6 : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_23 M h) fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B) where
  relEqZero hAB := M.rel_eq_zero_of_le hAB
  hRelIdentity A B := M.rel_inf (subInProof_135 M h A) (subInProof_135 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [subtypeSubmoduleEq_4, subalgebraEndIdentity_4, comapSubmoduleEqSubalgebraEnd]
    exact MeasuredSubmoduleSystem.relIdentity_26 M.toMeasuredSubmoduleSystem _ _ _

private def submoduleSystemSub_18 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (submoduleSystem_23 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem strictLeAntisymm {ι : Type} [Fintype ι] {A : ℕ → (submoduleSystem_23 M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (subInProof_135 M h (A n)) B + M.rel B (subInProof_135 M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := subalgebraEnd_11 M h s
  refine (show B.subInProof_3 f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (SubmoduleSystem.Sub.iffIffSub.2 ⟨x, hx, rfl⟩)
  have hA : (subInProof_135 M h (A n)).subInProof_3 f ≤ subInProof_135 M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.subInProof_3 f) ((subInProof_135 M h (A n)).subInProof_3 f) ≤ M.rel B (subInProof_135 M h (A n)) := by
    rw [← MeasuredSubmoduleSystem.relIdentity M.toMeasuredSubmoduleSystem, MeasuredSubmoduleSystem.relIdentity_56 M.toMeasuredSubmoduleSystem]
    exact MeasuredSubmoduleSystem.relBound M.toMeasuredSubmoduleSystem _ ((SubmoduleSystem.Sub.galoisConnectionSub f).le_u_l _)
  exact (MeasuredSubmoduleSystem.relBound_2 M.toMeasuredSubmoduleSystem _ ((subInProof_135 M h (A n)).subInProof_3 f) _).trans
    ((add_le_add h1 (MeasuredSubmoduleSystem.relBound_3 M.toMeasuredSubmoduleSystem hA _)).trans_eq (add_comm _ _))

theorem submoduleSystemGtRel_8 :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_23 M h) (fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B))
      (submoduleSystemGtRel_6 M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => subInProof_135 M h (A n))
          hA hfin
        ⟨submoduleSystemSub_18 M h B (strictLeAntisymm M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => subInProof_135 M h (A n))
          hA hfin
        ⟨submoduleSystemSub_18 M h B (strictLeAntisymm M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def submoduleSystemRel : FiniteMassSubmoduleSystem.{u} S := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_23 M h)
  (fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B)) (submoduleSystemGtRel_6 M h)) (submoduleSystemGtRel_8 M h)
end Over

structure AppSubMatrixDistribSMulData (M : FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hSubGt : ∀ ι [Fintype ι] A, rank (app ι A) = rank A
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  hAppIdentity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap R S))
private theorem arithmeticActionIdentity_159 {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    arithmeticAction W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [arithmeticActionEqSum]

section Fractions
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem iffAlgebraMapSmulMulComm {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem distribSMulToLinearMap : M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (arithmeticAction M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.comap_mem _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, iffAlgebraMapSmulMulComm hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [arithmeticActionEqSum, neg_add_eq_zero]
  exact eq_comm
private theorem kerSubmoduleSystemMem {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : arithmeticAction M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [actIdentity, arithmeticActionEqEval] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [actIdentity, arithmeticActionEqEval]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [aEqB_4 hle (subInfBotEq hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [actIdentity, arithmeticActionEqEval] at hzx
  exact ((funext fun i => (iffAlgebraMapSmulMulComm hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem existsDistribSMulToLinearMap (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have hd : ∀ s : S, M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; distribSMulToLinearMap M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; kerSubmoduleSystemMem M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (submoduleSystemRel M hd).Sub ι := fun ι _ =>
      { toFun := fun A => submoduleSystemSub_18 M hd A (hs A)
        invFun := subInProof_135 M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨submoduleSystemRel M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (arithmeticAction M.W t) ↔ ∃ z ∈ A.1, arithmeticAction M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, arithmeticActionEqAlgebraMap]
  · show arithmeticAction M.W t y ∈ B.1 ↔ arithmeticAction M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [arithmeticActionEqAlgebraMap]
private theorem bijectiveAlgebraMap {M : FiniteMassSubmoduleSystem.{u} R} {q : R}
    (h : SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((arithmeticActionIdentity_159 q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [aEqB_4 le_top (subInfBotEq h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [arithmeticActionIdentity_159] using congrFun hy ()⟩

private theorem existsMatrixIdentityArithmeticAction (M : FiniteMassSubmoduleSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (bijectiveAlgebraMap (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine existsDistribSMulToLinearMap M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem existsKillSubmoduleSystem (M : FiniteMassSubmoduleSystem.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have hq0Impl : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, arithmeticActionIdentity_159 q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have hkerImpl : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, hq0Impl]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, hkerImpl⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine existsDistribSMulToLinearMap M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem existsNonZeroDivisorsNeZero (M : FiniteMassSubmoduleSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} ℚ, Nonempty (AppSubMatrixDistribSMulData M N) :=
  existsMatrixIdentityArithmeticAction M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem existsZMod_2 (M : FiniteMassSubmoduleSystem.{u} ℤ) (n : ℕ)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} (ZMod n), Nonempty (AppSubMatrixDistribSMulData M N) :=
  existsKillSubmoduleSystem M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
