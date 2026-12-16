module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι : Type} [hι : Fintype ι]

structure SubBotInfAppData (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap t ∈ C ι

theorem botInfGt (𝒰 : Set (M.Sub Unit)) : SubBotInfAppData fun ι _ => {A | GeneratedBy 𝒰 ι A} where
  bot ι _ := GeneratedBy.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace SubBotInfAppData
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem ringHomIffBind (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : SubBotInfAppData C)
include h

theorem rangeGt :
    SubmoduleBotMemInfMemBotMemData R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, hFieldRangeIdentity⟩ ⟨hb, AffineHeightSubfieldCondition⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf hFieldRangeIdentity AffineHeightSubfieldCondition⟩
  sup_mem := fun ⟨ha, hFieldRangeIdentity⟩ ⟨hb, AffineHeightSubfieldCondition⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup hFieldRangeIdentity AffineHeightSubfieldCondition⟩
  map_mem t := fun ⟨ha, hFieldRangeIdentity⟩ => ⟨M.map_mem t ha, fun {_} => h.map t hFieldRangeIdentity⟩
  aMemComap := by
    rintro ι κ i₁ _ t B ⟨hb, AffineHeightSubfieldCondition⟩
    refine ⟨M.comap_mem t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t AffineHeightSubfieldCondition

def linearIndependentEqInl : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.rangeGt

def mvPolynomialIdentity_12 : h.linearIndependentEqInl.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

theorem rangeIdentity_16 : Set.range (h.mvPolynomialIdentity_12.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (ringHomIffBind A).2 hA⟩, rfl⟩⟩

theorem aMembership_15 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.linearIndependentEqInl where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (ringHomIffBind _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
end SubBotInfAppData

theorem Hom.appGt_2 (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    SubBotInfAppData fun ι _ => {B | ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, GeneratedBy.bot ι, φ.appEqBot⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.appIdentity, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.appIdentity_3, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.app_map, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.comap t, hB.comap t, by rw [φ.app_comap, e]⟩

theorem Hom.powIdentity_17 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : GeneratedBy 𝒰 ι B) :
    ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.appGt_2 𝒱).aMembership_15 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem submoduleSystemGt_3 (h : SubmoduleSystem.SubBotInfAppData C) :
    SubmoduleSystem.SubBotInfAppData fun ι _ => RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) (C ι) where
  bot ι _ := RealValuedLattice.sInclusion_2 _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := RealValuedLattice.infClosedInProof (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := RealValuedLattice.supClosedInProof (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (subBound_7 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.comap t, h.comap t hB, (comapSubmoduleBound t A B).trans_lt hAB⟩

theorem relGt (h : SubmoduleSystem.SubBotInfAppData C) :
    SubmoduleSystemRelSubRelMapData_2 h.linearIndependentEqInl fun A B => M.rel (h.mvPolynomialIdentity_12.app _ A) (h.mvPolynomialIdentity_12.app _ B) where
  relEqZero hAB := M.rel_eq_zero_of_le (h.mvPolynomialIdentity_12.mono hAB)
  hRelIdentity A B := (h.mvPolynomialIdentity_12.appIdentity A B).symm ▸ M.rel_inf _ _
  rel_add hCB hBA := M.rel_add (h.mvPolynomialIdentity_12.mono hCB) (h.mvPolynomialIdentity_12.mono hBA)
  rel_map t A B := by rw [SubmoduleSystem.Hom.appIdentity_3, h.mvPolynomialIdentity_12.app_map, h.mvPolynomialIdentity_12.app_comap]; exact M.rel_map t _ _

theorem bMembership_5 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ RealValuedLattice.isAlgClosedIsLocalRing s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, relDistinct, relIdentity_4, RealValuedLattice.relIdentity_2, add_comm] using hn

theorem subRel (h : SubmoduleSystem.SubBotInfAppData C)
    (hc : ∀ ι [Fintype ι], RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) (C ι) ⊆ C ι) : StrictSubRelRelMapData_2
    (MeasuredSubmoduleSystem.subringLinearMap h.linearIndependentEqInl (fun A B => M.rel (h.mvPolynomialIdentity_12.app _ A) (h.mvPolynomialIdentity_12.app _ B)) (relGt h)) where
  strict hAB := M.strict hAB
  fin := relDistinct _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.mvPolynomialIdentity_12.app ι (A n)) (fun _ _ hmn => h.mvPolynomialIdentity_12.mono (hA hmn)) hb
        exact ⟨⟨B.1, (SubmoduleSystem.SubBotInfAppData.ringHomIffBind B).2 <| hc ι <| bMembership_5
          (A := (h.mvPolynomialIdentity_12.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.mvPolynomialIdentity_12.app ι (A n)) (fun _ _ hmn => h.mvPolynomialIdentity_12.mono (hA hmn)) hb
        exact ⟨⟨B.1, (SubmoduleSystem.SubBotInfAppData.ringHomIffBind B).2 <| hc ι <| bMembership_5
          (A := (h.mvPolynomialIdentity_12.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
