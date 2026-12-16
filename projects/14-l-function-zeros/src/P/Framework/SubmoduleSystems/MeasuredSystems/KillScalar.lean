module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import P.Framework.SubmoduleSystems.MeasuredSystems.DisjointUnion
import P.Framework.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def InrInlCondition_6 (M : SubmoduleSystem.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem iffEnd {f : M.W →ₗ[R] M.W} : M.InrInlCondition_6 f ↔ ∃ Γ, CompLeftFromRowsTheory.InrInlCondition_4 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem InrInlCondition_6.mul {f g : Module.End R M.W} (hf : M.InrInlCondition_6 f) (hg : M.InrInlCondition_6 g) : M.InrInlCondition_6 (f * g) :=
  (iffEnd.1 hf).elim fun _ hΓ => (iffEnd.1 hg).elim fun _ hΔ => iffEnd.2 ⟨_, hΓ.mul hΔ⟩
theorem InrInlCondition_6.add {f g : Module.End R M.W} (hf : M.InrInlCondition_6 f) (hg : M.InrInlCondition_6 g) : M.InrInlCondition_6 (f + g) :=
  (iffEnd.1 hf).elim fun _ hΓ => (iffEnd.1 hg).elim fun _ hΔ => iffEnd.2 ⟨_, hΓ.add hΔ⟩
theorem algebraMapEnd_2 (r : R) : M.InrInlCondition_6 (algebraMap R (Module.End R M.W) r) :=
  iffEnd.2 ⟨_, CompLeftFromRowsTheory.algebraMapEnd (M := M) r⟩
def subalgebraEnd (M : SubmoduleSystem.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.InrInlCondition_6 f}
  mul_mem' := InrInlCondition_6.mul
  add_mem' := InrInlCondition_6.add
  algebraMap_mem' := algebraMapEnd_2
def evalDistinctEqComapSubmodule (f : M.subalgebraEnd) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem comapSubmoduleIffInr {f : M.subalgebraEnd} {x} : x ∈ (evalDistinctEqComapSubmodule f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem subalgebraEndSub (f : M.subalgebraEnd) : CompLeftFromRowsTheory.InrInlCondition_4 (evalDistinctEqComapSubmodule f) f.1 :=
  fun _ => comapSubmoduleIffInr
theorem linearMapMembership (f : M.subalgebraEnd) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  CompLeftFromRowsTheory.submoduleSubEq (subalgebraEndSub f).inrIff_7 A ▸ (CompLeftFromRowsTheory.subInProof_128 _ A).2
def Sub.subInProof_3 (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), linearMapMembership f A⟩
theorem comapMembership_4 (f : M.subalgebraEnd) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  CompLeftFromRowsTheory.comapIdentity_12 (subalgebraEndSub f).inrIff_7 A ▸ (CompLeftFromRowsTheory.subInProof_126 _ A).2
def Sub.subInProof_18 (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), comapMembership_4 f A⟩
theorem Sub.iffIffSub {f : M.subalgebraEnd} {A : M.Sub ι} {y} :
    y ∈ (A.subInProof_3 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.iffIffSub_2 {f : M.subalgebraEnd} {A : M.Sub ι} {x} :
    x ∈ (A.subInProof_18 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.galoisConnectionSub (f : M.subalgebraEnd) : GaloisConnection (Sub.subInProof_3 (ι := ι) f) (Sub.subInProof_18 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mulIdentity_15 (f g : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_3 (f * g) = (A.subInProof_3 g).subInProof_3 f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.aIdentity_4 (A : M.Sub ι) : A.subInProof_3 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.botIdentity (A : M.Sub ι) : A.subInProof_3 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.addBound_11 (f g : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_3 (f + g) ≤ A.subInProof_3 f ⊔ A.subInProof_3 g := by
  rw [Sub.iffIffConst, Sub.subMatrixEq_2]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem arithmeticActionIdentity_176 (f : M.subalgebraEnd) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f.1 (x i)) = fun k => f.1 (arithmeticAction M.W t x k) := by
  funext k
  simp only [arithmeticActionEqSum, map_sum, map_smul]
theorem Sub.subtypeSubmoduleEq (f : M.subalgebraEnd) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).subInProof_3 f = (A.subInProof_3 f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.subInProof_3, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (arithmeticActionIdentity_176 f t x).symm)
theorem Sub.subMatrixEq_4 (f : M.subalgebraEnd) (U : M.Sub Unit) :
    (U.pow ι).subInProof_3 f = (U.subInProof_3 f).pow ι := by
  ext y
  simp only [Sub.iffIffSub, Sub.aevalMemSubmodule_3]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def linearMapProj (t : Matrix κ ι M.subalgebraEnd) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem sumIdentity_15 (t : Matrix κ ι M.subalgebraEnd) (x : ι → M.W) (k : κ) :
    linearMapProj t x k = ∑ i, (t k i).1 (x i) := by
  simp [linearMapProj, LinearMap.sum_apply]
theorem inrIff_3 (t : Matrix κ ι M.subalgebraEnd) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = linearMapProj t fun i => x (.inl i) :=
  ⟨_, (CompLeftFromRowsTheory.subInProof_115 fun k i => evalDistinctEqComapSubmodule (t k i)).2, fun x => by
    simp only [CompLeftFromRowsTheory.inrIff_8 fun k i => subalgebraEndSub (t k i), funext_iff, sumIdentity_15]⟩
theorem memInrIffMem (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : A.1.map (linearMapProj t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := inrIff_3 t
  exact CompLeftFromRowsTheory.submoduleSubEq (G := ⟨Γ, hΓ⟩) h A ▸ (CompLeftFromRowsTheory.subInProof_128 _ A).2
theorem comapMembership_2 (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) :
    B.1.comap (linearMapProj t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := inrIff_3 t
  exact CompLeftFromRowsTheory.comapIdentity_12 (G := ⟨Γ, hΓ⟩) h B ▸ (CompLeftFromRowsTheory.subInProof_126 _ B).2
def Sub.subInProof_34 (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (linearMapProj t), memInrIffMem t A⟩
def Sub.subInProof_53 (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (linearMapProj t), comapMembership_2 t B⟩
theorem mulEqSub {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.subalgebraEnd, e * e = e ∧ Sub.subInProof_3 e ⊤ = A ∧ Sub.subInProof_3 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := CompLeftFromRowsTheory.recDistinct h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have zIdentity_18 : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, iffEnd.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => zIdentity_18 _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => zIdentity_18 _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem linearMapCongrFunEq {e : M.subalgebraEnd} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem rangeIffPresheaf {g : M.subalgebraEnd} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.subInProof_3 g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem eIdentity_7 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e')
    (h₁ : Sub.subInProof_3 e (⊤ : M.Sub Unit) = Sub.subInProof_3 e' ⊤)
    (h₂ : Sub.subInProof_3 (1 - e) (⊤ : M.Sub Unit) = Sub.subInProof_3 (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.subalgebraEnd}, g' * g' = g' → Sub.subInProof_3 g (⊤ : M.Sub Unit) = Sub.subInProof_3 g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := rangeIffPresheaf.1 (h ▸ (rangeIffPresheaf (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, linearMapCongrFunEq hg']
  have h₃ := k (IsIdempotentElem.one_sub heImpl) h₂
  simpa [mul_sub, sub_mul, k heImpl h₁] using h₃.symm
theorem subIff_10 {e : M.subalgebraEnd} (he : e * e = e) (S : M.Sub ι) :
    S.subInProof_3 e ≤ S ↔ S = S ⊓ Sub.subInProof_3 e ⊤ ⊔ S ⊓ Sub.subInProof_3 (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.iffIffConst.2 ?_⟩
  · refine le_antisymm (Sub.iffIffConst.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.iffIffConst.1 hS ⟨x, hx, rfl⟩
    rw [Sub.subMatrixEq_2, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.subMatrixEq_2] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [linearMapCongrFunEq he]
private theorem Sub.leAntisymmSubEq (f : M.subalgebraEndˣ) (A : M.Sub ι) :
    A.subInProof_3 f.1 = A.subInProof_18 f⁻¹.1 := by
  refine le_antisymm ((Sub.galoisConnectionSub _).le_iff_le.1 ?_) ?_
  · rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]
  · have h := (Sub.galoisConnectionSub f.1).monotone_l ((Sub.galoisConnectionSub (f⁻¹).1).l_u_le A)
    rwa [← Sub.mulIdentity_15, Units.mul_inv, Sub.aIdentity_4] at h
theorem appIdentity_12 (f : M.subalgebraEndˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.subInProof_3 f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.subInProof_3 f.1
        map_sup' := fun A B => (Sub.galoisConnectionSub f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.leAntisymmSubEq] using (Sub.galoisConnectionSub (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.leAntisymmSubEq] using (Sub.galoisConnectionSub (f⁻¹).1).u_top
        map_bot' := (Sub.galoisConnectionSub f.1).l_bot }
     app_map := fun t A => Sub.subtypeSubmoduleEq f.1 t A
     app_comap := fun t B => by
       show (B.comap t).subInProof_3 f.1 = (B.subInProof_3 f.1).comap t
       ext x
       simp only [Sub.leAntisymmSubEq, Sub.iffIffSub_2, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_176] },
    fun _ _ _ => rfl⟩
private theorem subtypeInrIffEq (f : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_3 f = CompLeftFromRowsTheory.subInProof_128 (CompLeftFromRowsTheory.subInProof_119 ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.submoduleSubEq (subalgebraEndSub f).inrIff_7 A).symm
private theorem subtypeComapIdentityEq (f : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_18 f = CompLeftFromRowsTheory.subInProof_126 (CompLeftFromRowsTheory.subInProof_119 ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.comapIdentity_12 (subalgebraEndSub f).inrIff_7 A).symm
theorem Hom.appIdentity_29 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) : ∃ ψ : M.subalgebraEnd →ₐ[R] N.subalgebraEnd,
    (∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subInProof_3 f) = (φ.app ι A).subInProof_3 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subInProof_18 f) = (φ.app ι A).subInProof_18 (ψ f) := by
  have ex : ∀ f : M.subalgebraEnd, ∃ g : N.subalgebraEnd, CompLeftFromRowsTheory.InrInlCondition_4 (φ.app _ (evalDistinctEqComapSubmodule f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (subalgebraEndSub f).eNNRealIdentity φ; ⟨⟨g, iffEnd.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, CompLeftFromRowsTheory.InrInlCondition_4 Γ (f : M.subalgebraEnd).1 →
      CompLeftFromRowsTheory.InrInlCondition_4 (φ.app _ Γ) (g : N.subalgebraEnd).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).heightEqFinrank_4 ((subalgebraEndSub f).subEq h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.subalgebraEnd r) = algebraMap R N.subalgebraEnd r := fun r =>
    key _ _ (CompLeftFromRowsTheory.algebraMapEnd r)
      (CompLeftFromRowsTheory.appIdentity_39 φ r ▸ CompLeftFromRowsTheory.algebraMapEnd r)
  have hg : ∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f) := fun f => (hψ f).subEq (subalgebraEndSub (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((subalgebraEndSub f).mul (subalgebraEndSub g))
              (CompLeftFromRowsTheory.appIdentity_38 φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((subalgebraEndSub f).add (subalgebraEndSub g))
              (CompLeftFromRowsTheory.appIdentity_37 φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [subtypeInrIffEq, subtypeComapIdentityEq, CompLeftFromRowsTheory.appIdentity_36, CompLeftFromRowsTheory.appIdentity_32,
    CompLeftFromRowsTheory.appIdentity_27, hg] <;> rfl
end SubmoduleSystem

end ArithmeticProofFramework
