module
public import P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (O : M.Sub Unit)

def idealInclusion : M.W →ₗ[K] (BinaryForms.sNeMass ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjectiveComap : Function.Surjective (idealInclusion O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem idealInclusionIff {w : M.W} : idealInclusion O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem idealInclusionEqZero_4 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Stab f O) {w : M.W} (hw : idealInclusion O w = 0) : idealInclusion O (f.1 w) = 0 :=
  idealInclusionIff.2 (SubmoduleSystem.Sub.iffIffConst.1 hf (SubmoduleSystem.Sub.iffIffSub.2 ⟨_, idealInclusionIff.1 hw, rfl⟩))

theorem finrankBoundIffIdealInclusion {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (finrankBound ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => idealInclusion O (x i)) = y := by
  have spec := (subgroupEquivEqApp ⊤ O le_top).choose_spec ι S
  simp only [subEqTop, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => surjectiveComap O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => idealInclusion O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      idealInclusionIff.2 ((iffEquivIdentity _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem finrankBoundEqTop : finrankBound ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surjectiveFinrankBound ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((finrankBound ⊤ O le_top Unit).monotone le_top))

theorem finrankBoundIff {S T : M.Sub Unit} : finrankBound ⊤ O le_top Unit S ≤ finrankBound ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_, fun h => SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := finrankBoundIffIdealInclusion.1 (SubmoduleSystem.Sub.iffIffConst.1 h (finrankBoundIffIdealInclusion.2 ⟨x, hx, rfl⟩))
    have hxt : idealInclusion O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, idealInclusionIff.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := finrankBoundIffIdealInclusion.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (SubmoduleSystem.Sub.iffIffConst.1 h hx)
    refine finrankBoundIffIdealInclusion.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (idealInclusionIff (w := o i)).2 ho, add_zero]

theorem finrankBoundIdentity_8 {J : Sort*} (A : J → M.Sub Unit) :
    finrankBound ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, finrankBound ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (finrankBound ⊤ O le_top Unit)
      (fun X => (surjectiveFinrankBound ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := finrankBoundIff (O := O) (S := S) (T := (surjectiveFinrankBound ⊤ O le_top Unit X).choose)
    rwa [(surjectiveFinrankBound ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem finrankBoundBound_2 (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (finrankBound ⊤ O le_top Unit S) ≤ FiniteMassSubmoduleSystem.rank S := by
  have h₁ := FiniteMassSubmoduleSystem.valueNonneg_5 (S ⊓ piSubspace fun _ : Unit => O)
  have h₂ := FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_left : (S ⊓ piSubspace fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [finrankBoundIdentity]
  linarith

theorem subIdentity_26 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Stab f O) :
    ∃ g : (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd, ∀ w, g.1 (idealInclusion O w) = idealInclusion O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (BinaryForms.sNeMass ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => SubmoduleSystem.Sub.iffIffConst.1 hf (SubmoduleSystem.Sub.iffIffSub.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (idealInclusion O w) = idealInclusion O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (finrankBound ⊤ O le_top (Unit ⊕ Unit) (SubmoduleSystem.evalDistinctEqComapSubmodule f)).1, (finrankBound ⊤ O le_top (Unit ⊕ Unit) (SubmoduleSystem.evalDistinctEqComapSubmodule f)).2,
    fun y => finrankBoundIffIdealInclusion.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show idealInclusion O (x (.inr ())) = φ (idealInclusion O (x (.inl ())))
    rw [hφ, SubmoduleSystem.comapSubmoduleIffInr.1 hx]
  · obtain ⟨a, ha⟩ := surjectiveComap O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), SubmoduleSystem.comapSubmoduleIffInr.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem gIdentity_6 {g g' : (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd} (h : ∀ w, g.1 (idealInclusion O w) = g'.1 (idealInclusion O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := surjectiveComap O q; exact h w)

variable (O) in
theorem idealInclusionIdentity_25 : ∃ Φ : subalgebraSubalgebraEnd_2 O →ₐ[K] (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd,
    ∀ f w, (Φ f).1 (idealInclusion O w) = idealInclusion O (f.1.1 w) := by
  choose g hg using fun f : subalgebraSubalgebraEnd_2 O => subIdentity_26 (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := gIdentity_6 fun w => by rw [hg]; rfl
            map_mul' := fun a b => gIdentity_6 fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (idealInclusion O w))
              rw [hg, hg]
              rfl
            map_zero' := gIdentity_6 fun w => by rw [hg]; exact map_zero (idealInclusion O)
            map_add' := fun a b => gIdentity_6 fun w => by
              rw [hg]
              show idealInclusion O (a.1.1 w + b.1.1 w) = (g a).1 (idealInclusion O w) + (g b).1 (idealInclusion O w)
              rw [map_add, hg, hg]
            commutes' := fun c => gIdentity_6 fun w => by
              rw [hg]; exact map_smul (idealInclusion O) c w }, hg⟩

variable (O) in
def leTopInProof : subalgebraSubalgebraEnd_2 O →ₐ[K] (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd := (idealInclusionIdentity_25 O).choose

theorem leTopEqIdealInclusion (f : subalgebraSubalgebraEnd_2 O) (w : M.W) : (leTopInProof O f).1 (idealInclusion O w) = idealInclusion O (f.1.1 w) :=
  (idealInclusionIdentity_25 O).choose_spec f w

theorem finrankBoundIdentity_11 (f : subalgebraSubalgebraEnd_2 O) (S : M.Sub Unit) :
    (finrankBound ⊤ O le_top Unit S).subInProof_3 (leTopInProof O f) = finrankBound ⊤ O le_top Unit (S.subInProof_3 f.1) := by
  refine SubmoduleSystem.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hy
    obtain ⟨x, hx, rfl⟩ := finrankBoundIffIdealInclusion.1 hz
    exact finrankBoundIffIdealInclusion.2 ⟨_, SubmoduleSystem.Sub.iffIffSub.2 ⟨x, hx, rfl⟩, funext fun i => (leTopEqIdealInclusion f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := finrankBoundIffIdealInclusion.1 hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hx'
    exact SubmoduleSystem.Sub.iffIffSub.2 ⟨_, finrankBoundIffIdealInclusion.2 ⟨x, hx, rfl⟩, funext fun i => leTopEqIdealInclusion f (x i)⟩

theorem leTopEqFinrankBound (f : subalgebraSubalgebraEnd_2 O) : integrableGtNorm (leTopInProof O f) = finrankBound ⊤ O le_top Unit (integrableGtNorm f.1) := by
  unfold integrableGtNorm
  rw [← finrankBoundIdentity_11, finrankBoundEqTop]

theorem leTopEqZero {f : subalgebraSubalgebraEnd_2 O} (h : integrableGtNorm f.1 ≤ O) : leTopInProof O f = 0 := gIdentity_6 fun w => by
  rw [leTopEqIdealInclusion]
  exact idealInclusionIff.2 (SubmoduleSystem.Sub.iffIffConst.1 h (SubmoduleSystem.Sub.iffIffSub.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.grpOver {f : subalgebraSubalgebraEnd_2 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (leTopInProof O f) (finrankBound ⊤ O le_top Unit T) := by
  show (finrankBound ⊤ O le_top Unit T).subInProof_3 (leTopInProof O f) ≤ _
  rw [finrankBoundIdentity_11]
  exact (finrankBound ⊤ O le_top Unit).monotone h
end ArithmeticProofFramework.ResidueGeometry
