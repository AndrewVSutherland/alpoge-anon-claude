module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ResidueCoordinates.EvalEqZero
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.CoeIcoValNatCastOfLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem zModBound_15 {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (hDLtQ : d ≤ q)
    (hs : s = q / d) {B : MixedSampleSpace → Γ} {X : MixedSampleSpace → ZMod q} (hBX : IsUniformLocal (pairVariables B X)) :
    ∃ X' : MixedSampleSpace → ZMod (d * s), IsUniformLocal (pairVariables B X') ∧ eventProbability (fun o => lieLeNorm X o ≠ lieLeNorm X' o) ≤ (d : ℝ) / q := by
  classical
  have hDistLeLam : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have hrem : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨x2Impl, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) hDistLeLam
    have he2Impl : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) hDistLeLam
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt he2Impl] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he2Impl] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let equivOfBijective_10 := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, hEi⟩ := isRatLeSqrt (ZMod (d * s)) (Z := pairVariables B X) hBX.1
  have hNormLeExp : IsUniformLocal (pairVariables (pairVariables B X) E) := indepIff.2 ⟨hBX, hE, hEi.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) equivOfBijective_10)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := submoduleIndep hNormLeExp Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : IsUniformLocal (pairVariables (pairVariables B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (pairVariables (pairVariables B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (pairVariables (pairVariables B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, equivOfBijective_10]
      rw [heq]; exact hΨ
    exact submoduleSubmoduleHA h2
  · have himp : ∀ o, lieLeNorm X o ≠ lieLeNorm (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [lieLeNorm, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe himp) ?_
    have hXLeExp := submoduleHASubmodule hBX
    have hc := ZeroFreeHalfPlane.DivModUniqueSetOfOrTheory.cardBound_63 hXLeExp (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := hrem)
    rwa [ZMod.card] at hc

end ArtinLSeries.MatrixDimDimData.CoeIcoValNatCastOfLtTheory
