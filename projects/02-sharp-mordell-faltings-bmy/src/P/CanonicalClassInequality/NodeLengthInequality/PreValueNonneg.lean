import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace CharZeroInjectiveCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem valueNonneg_14 (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) {t : Ω} (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t)
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof} (hP : ModelRangeBoundGenParData X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨hG0Impl, hK0, hds⟩, -⟩ := prodEqZero.integerInProof_3 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := prodEqZero.mul L Ω F t hB X b S M hpre
  obtain ⟨hG3, hGen_3, hOneIdentity_14⟩ := (hmul _ hG0Impl).1 3
  obtain ⟨-, honeImpl, hNeInProof, hsecImpl, -⟩ := prodEqZero.one L Ω F t hB X b S M hpre _ hG3
  obtain ⟨-, -, hdegImpl⟩ := prodEqZero.deg L Ω F t hB X b S M hpre _ hG3
  obtain ⟨P₀⟩ := (@k.aevalEqAlgebraMap.ratFunc_8 L (S.K i) _ _ _ _).nonempty
  set β : S.endInProof := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, hcnImpl, logHeightLeFinrank⟩ := hP.gen β
  have hFormIdentity := (k.form.sSupInProof L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have subgroupInProof_124 : hdivImpl M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [hGen_3, hK0]
  have hmem : s ∈ arithmeticInProof_51 M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (hsecImpl s).2 ⟨?_, ?_⟩
    · rw [subgroupInProof_124]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.mvPolynomialEqEval_2 X 3 j s ≤ 1 := by
        rw [hFormIdentity] at hcnImpl
        exact (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X 3 i s) (Finset.mem_univ j)).trans hcnImpl
      rw [(hOneIdentity_14 j).2.2, (hds j).2]
      simpa [EtaleCoordinates.mvPolynomialEqEval_2, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.idealMvPowerSeries β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((prodEqZero.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have hMvPolynomialIdentity_3 : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact logHeightLeFinrank
  obtain ⟨ha0, hPBound_8⟩ := hR.2.2.2.mp hMvPolynomialIdentity_3
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := hPBound_8.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have hGenDistinct_3 : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := hG3.ne β
  have hvs : M.v β.1 s = arithmeticInProof_21 M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(honeImpl β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr hGenDistinct_3)).mp hv1
  have h0 := hdegImpl s hmem β.1 hvs
  rw [(hOneIdentity_14 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end CharZeroInjectiveCondition

theorem preValueNonneg : FinrankConditionCutOutInWeight_2 := by
  intro k prodEqZero L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := CharZeroInjectiveCondition.valueNonneg_14 k prodEqZero hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨hG0Impl, hK0, hds⟩, -⟩ := prodEqZero.integerInProof_3 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := prodEqZero.mul L Ω F t hB X b S M hpre
  have hpowImpl : ∀ n : ℕ, TopSizeFinModelData M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ hdivImpl M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, arithmeticInProof_19 M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ hG0Impl).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have hNeInProof : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, SubringSubtypeCondition, hEqInProof_36, hRangeNotMem, hle⟩ := (prodEqZero.ioiExp L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) hNeInProof
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * SubringSubtypeCondition, ?_⟩⟩
    obtain ⟨hPolynomialDvdG, hKn, hdn⟩ := hpowImpl n
    obtain ⟨hG, hK, hvImpl⟩ := (hmul _ hPolynomialDvdG).2.1 SubringSubtypeCondition hEqInProof_36
    refine ⟨hG, by rw [hK, hKn, hRangeNotMem, add_zero], fun i => ?_⟩
    rw [(hvImpl i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro hRangeBoundEqOnePoint n hn3
    have hvalImpl : ∀ i, S.val i = 0 := fun i => by simp [FintFieldAlgRedData.val, hRangeBoundEqOnePoint]
    have ihInProof_2 : ∀ β : S.endInProof, S.topInProof β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.rangeBound := by simpa [FintFieldAlgRedData.rangeBound] using h
      simp [hRangeBoundEqOnePoint] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have honeImpl : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [ihInProof_2]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (hpowImpl n).1, (hpowImpl n).2.1, fun i => ?_⟩
    rw [(hpowImpl n).2.2 i, hvalImpl i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (honeImpl j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end Arithmetic.Parshin.CanonicalClassInequality
