module
public import P.SmallPlaneModels.BranchClasses.BranchHUinv
public import P.SmallPlaneModels.BranchClasses.EncardLePow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData} {φ : Type} [Finite φ]
include hG

private theorem NumData.SizePolyCentreClassesData.encardEqPow {κ : Type} {N : ℕ} {t : NumData κ N S}
    (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b)) {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {ρ : R →+* S}
    (h : ν.SymplecticGroupElimCondition ρ t.matrixInProof_74) : ∃ t₀ : NumData κ N R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).iciBound
    hG (ht.eqn c)
  choose τ hτ tendstoAtTop_25 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).toRingHomIdentity
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, tendstoAtTop_25⟩⟩
  cases t
  simp only [NumData.toFunAdditive, hχ, hτ]

theorem PadicValNatData.SizePolyCentreClassesData.encardEqPow {t : PadicValNatData s φ S} (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S), ν.SymplecticGroupElimCondition ρ Z →
        ∃ t₀ : PadicValNatData s φ R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).matrixInProof_74) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.ArithmeticCarrierCarrier ≤ G^[i + 15] b := hG.up (hs.cardLePow_15 hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).matrixInProof_74).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encardLeCard (hG.up hφ (by omega)) fun f =>
        hG.encardLeCard hη fun η => (ht.table f η).matrixLePow_33 hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encardLeCard (hG.up hφ (by omega)) fun f =>
        hG.rangeLeG (hG.up (cardLePow_12 hG hs.model.genusImpl) (by omega)) _
    exact hG.encardLePow_2 (hG.encardLePow h1 h2) (by omega)
  · choose sc hscImpl encardInProof_10 using fun f c =>
      h.submatrixIdentity_5 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb htbImpl numDataTable using fun f η => NumData.SizePolyCentreClassesData.encardEqPow hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨encardInProof_10, numDataTable⟩⟩
    cases t
    simp only [PadicValNatData.toFunAdditive, hscImpl, htbImpl]

theorem BaseClassesClassesData.SizePolyCentreClassesData.encardEqPow {t : BaseClassesClassesData s φ S} (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S), ν.SymplecticGroupElimCondition ρ Z →
        ∃ t₀ : BaseClassesClassesData s φ R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  obtain ⟨subringInProof_16, insertOnePoint, hb⟩ := CoreBranchComputableGtBranchData.SizePolyCentreClassesData.encardEqPow hG ht.base hs
  obtain ⟨ZcImpl, hZc, hc⟩ := PadicValNatData.SizePolyCentreClassesData.encardEqPow hG ht.classes hs hφ
  refine ⟨subringInProof_16 ∪ ZcImpl ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (branchInProof s.σ.g 4)) ≤ G^[i + 31] b := hG.cardLePow_4 (hG.up
      (powBoundInProof_100 hG (i := i + 2) (hG.up hs.model.genusImpl (by omega)) (hG.subalgebraBound (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.encardLeCard hφ' fun f => hG.rangeLeG hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encardLePow_2 (hG.encardLeCard hφ' fun f => hG.rangeLeG hd _) (by omega)
    have hbc : (subringInProof_16 ∪ ZcImpl ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encardLePow (hG.encardLePow_2 (hG.encardLePow insertOnePoint hZc) (by omega)) hθ
    exact hG.encardLePow_2 (hG.encardLePow hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, hMonoInl_2⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, hMonoInl⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.submatrixIdentity_5 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.submatrixIdentity_5 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨hMonoInl_2, hMonoInl, hθs, hMs⟩⟩
    cases t
    simp only [BaseClassesClassesData.toFunAdditive, hb₀, hc₀, hθ, hM]

end Arithmetic.CurveReduction
