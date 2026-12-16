module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.AppBot

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R]

theorem Sub.subIdentity_33 {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.comap (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap k ⊥ ⊓ Sub.comap p ⊥ :=
  Sub.ext fun x => by
    simp [arithmeticActionEqElim, funext_iff, Sum.forall, and_comm]

theorem algebraMapEqMatrixDependent (M N : SubmoduleSystem.{u} R) : ∃ (P : SubmoduleSystem.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → SubmoduleSystem.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := appIdentity_19 (N := F) true
  obtain ⟨ψ, hψ⟩ := appIdentity_19 (N := F) false
  exact ⟨SubmoduleSystem.productSubmodules F, φ, ψ, fun A B =>
    ⟨productSubmodulesSub fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open SubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem subEqMatrix (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    rank ((S ⊓ Sub.comap k ⊥).map p : M.Sub ι) =
      rank (S.map (Matrix.fromRows p k) : M.Sub _) - rank (S.map k : M.Sub κ) := by
  have h1 := rank_eq_rank_map_add_rank_inf_ker (Matrix.fromRows p k) S
  rw [Sub.subIdentity_33, ← inf_assoc] at h1
  linarith [rank_eq_rank_map_add_rank_inf_ker k S, rank_eq_rank_map_add_rank_inf_ker p (S ⊓ Sub.comap k ⊥)]

theorem subIdentity_61 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.pi U).map t = (⨆ i, Sub.columnImage (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [submoduleSystemIdentity_2 (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    rank (M := M) (⨆ i, Sub.columnImage (fun k => t k i) (U (a i))) =
      rank (M := N) (⨆ i, Sub.columnImage (fun k => t k i) (V (a i))))
include hU hV h

theorem appTag {P : SubmoduleSystem.{u} R} (φ : P.Hom M.toSubmoduleSystem) (ψ : P.Hom N.toSubmoduleSystem) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : GeneratedBy (Set.range W) ι A) : rank (M := N) (ψ.app ι A) = rank (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.subEqSubmoduleSystem
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.appEqTop, hU], by rw [ho, Hom.appEqTop, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      rank (M := N) ((Sub.pi fun j => V (a j)).map t) =
        rank (M := M) ((Sub.pi fun j => U (a j)).map t) := fun t => by
    rw [subIdentity_61, subIdentity_61, h a fun k i => t k ((), i)]
  simp only [Hom.app_map, Hom.appIdentity, Hom.app_comap, Hom.appEqBot, Hom.appEqSub, ha]
  rw [subEqMatrix, subEqMatrix, key, key]

theorem subRange (hgen : ∀ (ι : Type) [Fintype ι],
      RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) {A | GeneratedBy (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ j, χ.app Unit (U j) = V j) ∧ SubAppCondition χ := by
  obtain ⟨P, φ, ψ, hP⟩ := SubmoduleSystem.algebraMapEqMatrixDependent M.toSubmoduleSystem N.toSubmoduleSystem
  choose W hW using fun j => hP (U j) (V j)
  have hC := botInfGt (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.linearIndependentEqInl.Sub ι) => appTag hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.rangeIdentity_16.subset ⟨A, rfl⟩)
  have hd : SubmoduleSystem.Hom.OverValuationCondition_2 (N := M.toCompleteMeasuredSubmoduleSystem.toMeasuredSubmoduleSystem) (φ.comp hC.mvPolynomialIdentity_12) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.powIdentity_17 φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.mvPolynomialIdentity_12.app ι) := hC.rangeIdentity_16.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.appIdentity_10, hA, relEqENNReal_2, relEqENNReal_2,
      ← ENNReal.ofReal_add (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _), ← RealValuedLattice.relIdentity_2,
      RealValuedLattice.supCommInfCommEq]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨hOneIdentity_22, hContDiffAtIdentity_7⟩, -⟩ := hd.castSuccEqLast (P := N.toCompleteMeasuredSubmoduleSystem) (ψ.comp hC.mvPolynomialIdentity_12) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, relEqENNReal_2, RealValuedLattice.rel, Hom.appIdentity_10, ← Hom.appIdentity,
        subCardEq, hlg]
  refine ⟨χ, fun j => ?_, coneSub fun ι _ A B => by rw [hContDiffAtIdentity_7, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.mvPolynomialIdentity_12.app Unit) :=
    hC.rangeIdentity_16.symm.subset (GeneratedBy.gen ⟨j, rfl⟩)
  simpa only [Hom.appIdentity_10, hA, hW] using hOneIdentity_22 Unit A
end Tagged
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
