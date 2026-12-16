import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties
namespace IterPatchTheory
variable {σ : DepTauCardDepData} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : GenData σ A)

theorem prodMemF (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.toAffinePoint j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem mvPolynomialEqAeval (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.toAffinePoint j).mvPolynomialEqAeval φ β x i = P.mvPolynomialEqAeval (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem natDegreeIdentity (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.toAffinePoint j).natDegreeIdentity φ β x w = P.natDegreeIdentity (φ.comp j) β x w := by
  simp only [GenData.natDegreeIdentity, GenData.toAffinePoint, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : CramerGeneratesSolutionsGlobalData) {N : ℕ} {J : Type} [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A) (x : Fin N → K) :
    (subringInProof_3 (gen (toAffinePoint j G)) φ x ↔ subringInProof_3 (gen G) (φ.comp j) x) ∧
      (subringInProof_3 (gen G) (φ.comp j) x → tangent (gen (toAffinePoint j G)) φ x = tangent (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end IterPatchTheory
open IterPatchTheory

theorem resRingHomMap : CramerGeneratesSolutionsGlobalData → DerivationCondition_8 := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → AddSubmonoidSubmoduleCarrier σ.N' A), toAffinePoint (φ : A' →+* ℂ) (toAffinePoint j H) = toAffinePoint (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.toAffinePoint j).toAffinePoint (φ : A' →+* ℂ) = P.toAffinePoint (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [GenData.toAffinePoint, map_map]
  have e3Impl : ∀ a, (fun i => coeffIdentity_6 (δ' a) (toAffinePoint j G' i)) = toAffinePoint j fun i => coeffIdentity_6 (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, toAffinePoint, toAffinePoint, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have e4 : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), powGt_2 ϑ δ' (toAffinePoint j G') (P.toAffinePoint j) φ v = powGt_2 ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [powGt_2, differentiableOnGtFderiv, e1, e2, e3Impl]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, e4,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [prodMemF, mvPolynomialEqAeval, natDegreeIdentity, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.pts K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [natDegreeIdentity]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [e4, e4, e1, e2]
    exact this

end ProjectiveVarieties
