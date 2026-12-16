module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ExpConditionCondition_3
open Module

variable {g M : ℕ}

theorem elimEqAdd (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    mapsToIdentity τ (q + q') = mapsToIdentity τ q + mapsToIdentity τ q' := by
  simp only [mapsToIdentity, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def hEvenInProof (a : GenElimCondition g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zModEqA_4 [NeZero (M ^ 2)] (a : GenElimCondition g M) : (fun j => ((hEvenInProof a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [hEvenInProof]

section Group
variable {E H : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H)

theorem xIdentity_84 (y : E) : Θ.t 0 y = y := by
  have h := Θ.addGt_5 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem injectiveInProof_97 {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.addGt_5 b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem hEvenHaveI_2 : FilterConditionCondition_25 := by
  classical
  intro hSubmoduleLeM _ hVMemL _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz groupInProof_3
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have hM0Impl : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, dirInProof_11, -, -⟩ := hVMemL g M hM τ hEven hτ E x hx z ev hz
  have hw : ExpCondition_5 τ x w ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp ev) := (dirInProof_11 σ w).1 groupInProof_3
  obtain ⟨hHEven_5, -, hLogEmbeddingIdentity, -⟩ := hVMemL g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[AlgebraicClosureCarrier] E) := by
      obtain ⟨hNonunits_2, htow⟩ := hSubmoduleLeM E (GenElimCondition g M) Θ
      obtain ⟨Fg, hFg⟩ := hNonunits_2 G
      have hidImpl : Θ.RangeCondition_5 ⊥ (AlgHom.id AlgebraicClosureCarrier E) := fun y => by simp [xIdentity_84]
      obtain ⟨_, hrank, -⟩ := htow Fg E ⊥ G (AlgHom.id AlgebraicClosureCarrier E) Fg.val bot_le hidImpl hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let analyticAtId : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra hNeInProof
      push_neg at hNeInProof
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (analyticAtId a)
      have key : ∀ a : G, ρ ≠ ι.comp (analyticAtId a) := fun a h => hNeInProof a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (injectiveInProof_97 Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have hvImpl := hT.value (hEvenInProof a) z ev hz
    rw [zModEqA_4, ← ha] at hvImpl
    obtain ⟨m, hm⟩ := (hLogEmbeddingIdentity _).1 hvImpl
    refine (hR (w - z)).2 ⟨fun j => hEvenInProof a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = mapsToIdentity τ (fun j => (hEvenInProof a j : ℚ) / M) + mapsToIdentity τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← elimEqAdd]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [hEvenInProof, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, hAddSubgroupDistinct⟩ := (hR (w - z)).1 hΛ
    have hvImpl := hT.value n z ev hz
    have hzw : z + mapsToIdentity τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at hvImpl
    have h := DFunLike.congr_fun (hHEven_5 _ hvImpl) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ hAddSubgroupDistinct] at h
    exact h.symm

end ExpConditionCondition_3
end Arithmetic.AbelianHeights.Dual
