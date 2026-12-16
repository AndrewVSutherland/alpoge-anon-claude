module
public import P.SmallPlaneModels.BranchClasses.SizeLePow
public import P.SmallPlaneModels.BranchClasses.TransitionMap
public import P.SmallPlaneModels.BranchClasses.LeadingDenominatorConditionMap
import all P.SmallPlaneModels.BranchClasses.PolynomialMapRingHom

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem sumEqNum {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : SubgroupZModOnePointZModPairAddData κ R} (hm : 0 < m) (monicInProof_37 : L.G.Monic) (tableInProof_19 : CoeffNatDegreeCondition m L.π) (t : NumData κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.toFunAdditive f).τ γ * (L.toFunAdditive f).D ^ (∑ c, (L.toFunAdditive f).wt c * γ c) ∧
    ((rangeCoeff_5 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (rangeCoeff_5 n m (L.toFunAdditive f).G (L.toFunAdditive f).π (∏ c, (L.toFunAdditive f).num c ^ (γ c : ℕ))).comp
        (C (L.toFunAdditive f).ρ * X + C (L.toFunAdditive f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, NumData.toFunAdditive, SubgroupZModOnePointZModPairAddData.toFunAdditive], ?_⟩
  have hP : (∏ c, (L.toFunAdditive f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, SubgroupZModOnePointZModPairAddData.toFunAdditive]
  rw [hP, show (L.toFunAdditive f).G = L.G.map (mapRingHom f) from rfl, show (L.toFunAdditive f).π = L.π.map f from rfl,
    rangeCoeffIdentity_3 f hm monicInProof_37 tableInProof_19, Polynomial.map_comp]
  simp [SubgroupZModOnePointZModPairAddData.toFunAdditive]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem UnivSupCondition_2.sizeHcard (h : UnivSupCondition_2 ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : SubgroupZModOnePointZModPairAddData κ R} (hL : L.SizePolyCentreClassesData ν (G^[i] b)) (monicInProof_37 : L.G.Monic) (tableInProof_19 : CoeffNatDegreeCondition m L.π)
    {t : NumData κ N R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (H : (t.toFunAdditive ρ).MonicEqnRangeNumData (L.toFunAdditive ρ) n m) :
    (t.toFunAdditive π).MonicEqnRangeNumData (L.toFunAdditive π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.mulLeMax hn hm
  have hcp : ν.starRingEndEqPadicAlgCl.size L.toAffinePoint_8 ≤ G^[i + 2] b := hL.sizeLePow_20 hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.univLePow hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.transitionMapImpl hG (i := i + 3) (by omega)).starRingEndEqPadicAlgCl hG (i := i + 2)).transitionMapMinpolyBound hG (ht.eqn c) (H.monic c)
  · have hE : ν.finsuppEqAdd.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.toAffinePoint_8) *
        L.num c ^ j * C (L.D.comp L.toAffinePoint_8) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.finsuppEqAdd.infinitePlaceLeLogHeight hG (i := i + 9) (hG.rangeLePow_9 (hG.up (hG.succLeCastSucc hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.finsuppEqAdd.size (C (((t.χ c).coeff j).comp L.toAffinePoint_8)) ≤ G^[i + 6] b :=
        ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_5 hG (hG.up (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.finsuppEqAdd.size (L.num c ^ j) ≤ G^[i + 2] b := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.finsuppEqAdd.size (C (L.D.comp L.toAffinePoint_8)) ≤ G^[i + 6] b :=
        ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_5 hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.mulLeMax (hG.up (hL.weight c) (by omega)) (hG.coordLeWithZero hnm)) (by omega)
      have h4 := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG h3 hw
      have h5 := ν.finsuppEqAdd.mulLeMax hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.finsuppEqAdd.mulLeMax hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← rangeIdentity_149] at hd
    rw [← rangeIdentity_149]
    exact (h.transitionMapImpl hG (i := i + 20) (by omega)).mapRingHomDivisibility hG (i := i + 10) monicInProof_37 (hG.up hL.kerEqIdeal (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := sumEqNum (n := n) hm₀ monicInProof_37 tableInProof_19 t ρ γ
    obtain ⟨h3, h4⟩ := sumEqNum (n := n) hm₀ monicInProof_37 tableInProof_19 t π γ
    rw [← h3, ← h4]
    refine (h.transitionMapImpl hG (i := i + 34) (by omega)).powerSeriesEqRange hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.infinitePlaceLeLogHeight (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.mulLeMax (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.finsuppEqAdd.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.finsuppEqAdd.logLeCard hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.sizeLePow_23 hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.kerEqIdeal (by omega)) (hG.up hL.poly (by omega)) hP
      have hlinImpl : ν.starRingEndEqPadicAlgCl.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.starRingEndEqPadicAlgCl.add_memInProof hG (ν.starRingEndEqPadicAlgCl.mulLeMax hG (ν.sizeLePow_2 hG (hG.up hL.radius (by omega))) (ν.sizeLePow_4 hG (i := i)))
          (ν.sizeLePow_2 hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.sizeLePow_5 hG hT hlinImpl

theorem UnivSupCondition_2.sizeScale (h : UnivSupCondition_2 ν (G^[i + 80] b) π ρ) {s : BasisBranchData} (hs : s.SizePolyCentreClassesData (G^[i] b)) {φ : Type}
    {c : LinesBranchData s φ} {u : CoreBranchComputableGtBranchData s R} (hu : u.SizePolyCentreClassesData ν (G^[i] b)) {t : PadicValNatData s φ R}
    (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (H : (t.toFunAdditive ρ).LeadingDenominatorCondition c (u.toFunAdditive ρ)) :
    (t.toFunAdditive π).LeadingDenominatorCondition c (u.toFunAdditive π) := by
  intro f η hη
  have hH := H f η hη
  have hscImpl : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).toFunAdditive ρ).MonicEqnRangeNumData ((u.toFunAdditive ρ).fieldIdentity (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).toFunAdditive π).MonicEqnRangeNumData ((u.toFunAdditive π).fieldIdentity (fun c => π (t.scale f c)) η) _ _
  rw [CoreBranchComputableGtBranchData.fieldIdentityIdentity] at hH ⊢
  exact (h.transitionMapImpl hG (i := i + 80) le_rfl).sizeHcard hG (i := i + 30)
    (hG.up (cardLePow_12 hG hs.model.genusImpl) (by omega)) (hG.up (hs.powBoundInProof_240 hG) (by omega))
    (hG.up (hs.model.powBoundInProof_39 hG) (by omega)) (hG.up (hs.powBoundInProof_134 hG η) (by omega)) (s.valuePos_43 η)
    ((hu.fieldIdentity hG hs hscImpl η).mono (hG.powLeSize (by omega) le_rfl)) (u.subsingletonOrNontrivial_2 _).orderEqLeadingCoeff
    (u.subsingletonOrNontrivial_4 η) ((ht.table f η).mono (hG.powLeSize (by omega) le_rfl)) hH

end Arithmetic.CurveReduction
