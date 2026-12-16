module
public import P.SmallPlaneModels.BranchClasses.ModelPowBound
public import P.SmallPlaneModels.BranchClasses.SizeScale
public import P.SmallPlaneModels.BranchClasses.ModelPowBound2
public import P.SmallPlaneModels.BranchClasses.MultiplicityBound
public import P.SmallPlaneModels.BranchClasses.ClassesBase

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData} {ψ φ : Type}
include hG

theorem UnivSupCondition_2.keySize_2 (h : UnivSupCondition_2 ν (G^[i + 80] b) π ρ) (hs : s.SizePolyCentreClassesData (G^[i] b)) {c : PivotLineConeClassesData s φ}
    (hc : c.SizePolyCentreClassesData (G^[i] b)) {t : BaseClassesClassesData s φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (H : (t.toFunAdditive ρ).LeadingDenominatorCondition c) : (t.toFunAdditive π).LeadingDenominatorCondition c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.subalgebraBound (by have := c.cardDepLe f; omega)
  have hq : ∀ f, ν.size (t.base.computableGt_4 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.derivIdealSheafIterate_pow_le hG (hG.up ht.base.computableGt_4 (by omega)) (hε f)
  refine ⟨(h.transitionMapImpl hG (i := i + 60) (by omega)).modelPowBound hG hs ht.base H.base,
    h.sizeScale hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.logBound_2 hG) (by rw [map_one]; exact H.hClassesEqOne f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.mulLeMax hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.hClassesEqBase f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.cardDepLe f)).trans (by rw [mul_one]; exact hc.toAlgebraSubtype)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.derivIdealSheafIterate_pow_le hG ht.base.computableGt_4 hA) (by omega)) ?_
    rw [map_pow]
    exact H.hLe_32 f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (branchInProof s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact powBoundInProof_100 hG (i := i + 2) (hG.up hs.model.genusImpl (by omega)) (hG.subalgebraBound (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.contDiffEqFderiv f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.infinitePlaceLeLogHeight hG hcard fun l _ => hG.up (ν.mulLeMax hG (hG.up (ht.matrix f l) (by omega))
        (ν.aevalIdentityLeMax hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.inlTwoLe a)
        else 0) ≤ G^[i + 5] b :=
      ν.sizeLePow_10 hG (ν.mulLeMax hG (ν.mulLeMax hG (hG.up ht.base.U (by omega))
        (ν.derivIdealSheafIterate_pow_le hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.sizeLePow hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [BaseClassesClassesData.toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, NumData.toFunAdditive, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [BaseClassesClassesData.toFunAdditive, PadicValNatData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, NumData.toFunAdditive, coeff_map]
    exact hxy

theorem UnivSupCondition_2.keySize (h : UnivSupCondition_2 ν (G^[i + 80] b) π ρ) (hs : s.SizePolyCentreClassesData (G^[i] b)) {c : PivotSecondPowerLcInvData s ψ φ}
    (hc : c.SizePolyCentreClassesData (G^[i] b)) {t : BaseClassesPairLcInvData s ψ φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (H : (t.toFunAdditive ρ).LeadingDenominatorCondition c) : (t.toFunAdditive π).LeadingDenominatorCondition c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hsmImpl : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.sqrtBound_6 hG c f
  have hvalImpl : ∀ k, ν.size (t.base.valueImpl k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.transitionMapImpl hG (i := i + 60) (by omega)).modelPowBound hG hs ht.base H.base,
    h.sizeScale hG hs ht.base ht.classes H.classes,
    fun f => (h.transitionMapImpl hG (i := i + 60) (by omega)).modelPowBound_2 hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.cardDepLe f)).trans (by
        rw [mul_one]
        exact hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (mulLePow_19 hG hs.model.genusImpl))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.derivIdealSheafIterate_pow_le hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.updateInverse f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.cardDepLe f)).trans (by rw [mul_one]; exact hc.toAlgebraSubtype)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.derivIdealSheafIterate_pow_le hG ht.base.computableGt_4 hA) (by omega)) ?_
    rw [map_pow]
    exact H.hLe_32 f k hk
  · have := H.part f j k hjk
    rw [BaseClassesPairLcInvData.smallIdentity_2, show (t.toFunAdditive ρ).base = t.base.toFunAdditive ρ from rfl, CoreBranchComputableGtBranchData.valueIdentity_17,
      CoreBranchComputableGtBranchData.valueIdentity_17] at this
    rw [BaseClassesPairLcInvData.smallIdentity_2, show (t.toFunAdditive π).base = t.base.toFunAdditive π from rfl, CoreBranchComputableGtBranchData.valueIdentity_17,
      CoreBranchComputableGtBranchData.valueIdentity_17]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.mulLeMax hG (ν.coordLeWithZero hG (hvalImpl k) (hvalImpl j)) (ν.derivIdealSheafIterate_pow_le hG (hG.up (hsmImpl f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.mulLeMax hG (ν.derivIdealSheafIterate_pow_le hG (hsmImpl f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.hPartEqSmall f j k hjk
    rw [BaseClassesPairLcInvData.smallIdentity_2] at this
    rw [BaseClassesPairLcInvData.smallIdentity_2]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.mulLeMax hG (ht.part f j k) (ht.hPartEqSmall f j k)) (by omega)) (hG.up (hsmImpl f) (by omega)) this

end Arithmetic.CurveReduction
