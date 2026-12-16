module

public import P.SzpiroConjecture.ConductorCounting.CommSemiringDivisorsCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds MeasureTheory

private lemma powIffIcc {Z : ℝ} (hZImpl : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) hZImpl (by norm_num)]
  norm_num

private lemma zMODEqIcc {σ : ℤ} {V Z : ℝ} (hZImpl : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (corollariesInProof_20 σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ corollariesInProof_20 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * negCubicDiscr A B ∧
          ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ V}.ncard := by
  have hfin' : {q : ℤ × ℤ | q ∈ corollariesInProof_20 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ hfin', Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, corollariesInProof_20, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (powIffIcc hZImpl _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := hfin'.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(powIffIcc hZImpl q.1).1 h, ha⟩

private lemma volumeToReal_3 (evalEqNatDegree : VolumeToRealCondition) (htail : VolumeENNRealCondition)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (eqvInProof_56 : V ≤ Z) :
    |(volume (corollariesInProof_72 σ V Z)).toReal - volumeToReal σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, hZMOD⟩ := evalEqNatDegree σ hσ
  have hPowIdentity_451 : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans eqvInProof_56) _)
  have hUopenInProof := hZMOD V hV
  have hfin : volume (corollariesInProof_28 σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hUopenInProof
    have : 0 < volumeToReal σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have hCutEqMin : corollariesInProof_72 σ V Z ⊆ corollariesInProof_28 σ V := fun p hp => hp.1
  have hVolumeNeNeTopOfLeNeTop : volume (corollariesInProof_72 σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hCutEqMin)
  have hLogBound_50 : (volume (corollariesInProof_72 σ V Z)).toReal ≤ volumeToReal σ * V ^ ((5 : ℝ) / 6) := by
    rw [← hUopenInProof]
    exact ENNReal.toReal_mono hfin (measure_mono hCutEqMin)
  have hlowerImpl : volumeToReal σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (corollariesInProof_72 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← hUopenInProof]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hPowIdentity_451) ?_
    calc volume (corollariesInProof_28 σ V)
        ≤ volume (corollariesInProof_72 σ V Z ∪ {p : ℝ × ℝ | p ∈ corollariesInProof_28 σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (corollariesInProof_72 σ V Z) + volume {p : ℝ × ℝ | p ∈ corollariesInProof_28 σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (corollariesInProof_72 σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal hVolumeNeNeTopOfLeNeTop]
          exact add_le_add le_rfl (htail σ hσ V Z hV eqvInProof_56)
      _ = ENNReal.ofReal ((volume (corollariesInProof_72 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg hPowIdentity_451).symm
  rw [abs_le]
  constructor <;> linarith

theorem cardConditionHm : ZMODNcardConditionCondition := by
  intro lamInProof_84 cardCondition eReal_12 hclosedInProof rpowNonneg_2 argumentInProof_9 onePointData σ hσ V Z hV eqvInProof_56 m hm a b
  have hZImpl : 1 ≤ Z := hV.trans eqvInProof_56
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with hSubmoduleConditionEqMaxSubmodule
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, volumeToReal_2 σ V A with hSdef
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], volumeToReal_2 σ V A with hTdef
  set C := (volume (corollariesInProof_72 σ V Z)).toReal with hCdef
  set D := volumeToReal σ * V ^ ((5 : ℝ) / 6) with denInProof_12
  have hE1 : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * negCubicDiscr A B ∧
        ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [hTdef, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => lamInProof_84 σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := cardCondition σ hσ V (by linarith)
  have hE2Impl : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    eReal_12 (volumeToReal_2 σ V) _ c hbound hmono hanti m hm a _ _
  have hMap_3 : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := hclosedInProof σ hσ V Z hV hZImpl
  have hMap_7 : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    volumeToReal_3 rpowNonneg_2 argumentInProof_9 hσ (by linarith) eqvInProof_56
  have hdivImpl : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have hmainImpl : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (hdivImpl _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [hdivImpl (S - C), hdivImpl (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have dependsOnInProof_15 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow hZImpl (by norm_num)
  have locInl : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [zMODEqIcc (by linarith) (onePointData σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end Corollaries.ConductorCount
