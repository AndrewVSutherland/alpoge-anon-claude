module
public import P.SmallPlaneModels.BranchClasses.EncardEqPow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.encardEqPow {t : ModelMvPolynomialDualIsHomogeneous S} (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S), ν.SymplecticGroupElimCondition ρ Z →
        ∃ t₀ : ModelMvPolynomialDualIsHomogeneous R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  refine ⟨rangeCoeff_4 t.num ∪ rangeCoeff_4 t.den ∪ rangeCoeff_4 t.hSizeLeN_2 ∪ rangeCoeff_4 t.hSizeLeN_3 ∪
    biUnionSupport t.n ∪ biUnionSupport t.hSizeLeN_4 ∪ biUnionSupport t.a ∪ rangeCoeff_4 t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (hZImpl : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.encardLePow hZImpl (hG.encardLePow_2 hW hj)
    have h₂ {q : S[X][Y]} (hq : (sizeSizeZero S).finsuppEqAdd.size q ≤ G^[i] b) :
        (rangeCoeff_4 q).encard ≤ (G^[i + 5] b : ℕ) := (sizeSizeZero S).rangeCoeffLePow hG hq
    have h₁ {q : S[X]} (hq : (sizeSizeZero S).starRingEndEqPadicAlgCl.size q ≤ G^[i] b) :
        (biUnionSupport q).encard ≤ (G^[i + 5] b : ℕ) := hG.encardLePow_2 ((sizeSizeZero S).encardLePow_3 hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.encardLePow_2 (hG.encardLePow_4 (i := i) t.lcInv) (by omega)
    exact hG.encardLePow_2 (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.hSizeLeN_2)
      (by omega)) (h₂ ht.hSizeLeN_3) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.hSizeLeN_4) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, hPreIdentity⟩ := (h.mono fun x hx => by simp [hx]).iciBound hG ht.num
    obtain ⟨den, hden, helimInProof⟩ := (h.mono fun x hx => by simp [hx]).iciBound hG ht.den
    obtain ⟨pc, hpc, hMonoIciBound⟩ := (h.mono fun x hx => by simp [hx]).iciBound hG ht.hSizeLeN_2
    obtain ⟨analyticAtEqDet, hwc, hMonoIciBound_2⟩ := (h.mono fun x hx => by simp [hx]).iciBound hG ht.hSizeLeN_3
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).toRingHomIdentity hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).toRingHomIdentity hG ht.hSizeLeN_4
    obtain ⟨a, ha, hasImpl⟩ := (h.mono fun x hx => by simp [hx]).toRingHomIdentity hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).iciBound hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.submatrixIdentity_5 hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, analyticAtEqDet, n, w, t.hNBound_2, a, χ, l⟩, ?_,
      ⟨hPreIdentity, helimInProof, hMonoIciBound, hMonoIciBound_2, hns, hws, hG.up ht.hNBound_2 (by omega), hasImpl, hχs, hls⟩⟩
    cases t
    simp only [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.encardEqPow {t : BaseClassesPairLcInvData s ψ φ S} (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S), ν.SymplecticGroupElimCondition ρ Z →
        ∃ t₀ : BaseClassesPairLcInvData s ψ φ R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  obtain ⟨subringInProof_16, insertOnePoint, hb⟩ := CoreBranchComputableGtBranchData.SizePolyCentreClassesData.encardEqPow hG ht.base hs
  obtain ⟨ZcImpl, hZc, hc⟩ := PadicValNatData.SizePolyCentreClassesData.encardEqPow hG ht.classes hs hφ
  choose subringMvPolynomial_4 hZP hP using fun f => ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.encardEqPow hG (ht.pair f)
  refine ⟨subringInProof_16 ∪ ZcImpl ∪ (⋃ f, subringMvPolynomial_4 f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.hPartEqSmall x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.cardLePow_4 hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.cardBound_20 (hG.up hφ (by omega)) (hG.cardBound_20 hr hr)) (by omega)
    have hU : (⋃ f, subringMvPolynomial_4 f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.encardLePow_2 (hG.encardLeCard (hG.up hψ (by omega)) hZP) (by omega)
    have h₁ := hG.encardLePow (hG.encardLePow insertOnePoint hZc) hU
    have h₂ := hG.encardLePow h₁ (hG.rangeLeG hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.encardLePow_2 (hG.encardLePow h₂
      (hG.rangeLeG (hG.up hx (by omega)) fun x => t.hPartEqSmall x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, hMonoInl_2⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, hMonoInl⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ lcInvInProof_2 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.submatrixIdentity_5 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v hvImpl hvs using fun f k l => h.submatrixIdentity_5 hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨hMonoInl_2, hMonoInl, lcInvInProof_2, hus, hvs⟩⟩
    cases t
    simp only [BaseClassesPairLcInvData.toFunAdditive, hb₀, hc₀, hP₀, hu, hvImpl]

end Arithmetic.CurveReduction
