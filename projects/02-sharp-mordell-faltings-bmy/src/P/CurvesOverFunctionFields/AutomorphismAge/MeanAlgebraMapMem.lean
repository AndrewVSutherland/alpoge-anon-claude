import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset IntermediateField
open scoped NNReal Classical

namespace CastMinMinMulOfNonnegTheory

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem valuationEqOne_2 (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData) (t : Ω) (hb : ElimInrCondition L t) :
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => min 0 (logLeNatAbs (b.1 t))) ∧ eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => min 0 (logLeNatAbs (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : GenElimCondition L t, B.1 = ⊥ := ⟨GenElimCondition.numberFieldEqOne, rfl⟩
  obtain ⟨hCBound_2, π, -, -, hValuationIdentityIdentity_5, hSumOfSupportSubset, -⟩ := hM.maximalIdealEqLog B
  have ht0Impl : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, ht0Impl⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have hMapZeroDistinct_3 : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.ratFunc_4 L B.1 t₀ hMapZeroDistinct_3
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : PlaceImpl L B.1 => ((min 0 (P.valuationIdentity t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : PlaceImpl L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.valuationIdentity t₀) : ℤ) : ℝ) := fun P => rfl
  have hfunImpl : (fun b : FieldPointAbsoluteValueStrictData L t => min 0 (logLeNatAbs (b.1 t))) = fun b => ψ (π b) * b.mvPolynomialIdentity B := by
    funext b
    have hu := ((hM.valuationIdentity_2 B b).1)
    rw [hψ, show logLeNatAbs (b.1 t) = _ from hValuationIdentityIdentity_5 b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [hfunImpl]
  refine ⟨(hSumOfSupportSubset ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(hSumOfSupportSubset ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.sumMax L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have hmapImpl : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [hmapImpl]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have hFinrankEqIntermediateField : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have hNatDegreeLeAdd : (evalLePow L t₀).sumMax = 1 := by rw [hpd]; exact_mod_cast hFinrankEqIntermediateField
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (evalLePow L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hC.ratFunc_4 hMapZeroDistinct_3] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold EqnLocallyOpensToBaseData.sumMax at hNatDegreeLeAdd
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at hNatDegreeLeAdd
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(evalLePow L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, valuationIdentityIdentity_4 hC.ratFunc_4 hMapZeroDistinct_3]
    push_cast
    rcases le_total 0 (P.valuationIdentity t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(evalLePow L t₀ P)) = 1 := hNatDegreeLeAdd
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end CastMinMinMulOfNonnegTheory

theorem meanAlgebraMapMem : CanonConditionSpanConditionCondition_3 := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨cardInProof_126, π, -, -, -, hSumOfSupportSubset, hK0Membership⟩ := hM.maximalIdealEqLog N
  have hNormEqLtOfLeOfLt : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, hNormEqLtOfLeOfLt⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.frameCondition L N.1 ⟨t, hNormEqLtOfLeOfLt⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, hNormEqLtOfLeOfLt⟩, D, hD⟩
  let ψ : PlaceImpl L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have hInlIdentityIdentity_2 : canonInProof N = fun b => ψ (π b) * b.mvPolynomialIdentity N := by
    funext b
    show canonInProof N b = ((X.K (π b) : ℤ) : ℝ) * b.mvPolynomialIdentity N
    rw [hK0Membership X rfl b]; rfl
  have hs : SubmoduleColIdentityCondition (canonInProof N) := by rw [hInlIdentityIdentity_2]; exact (hSumOfSupportSubset ψ).1
  obtain ⟨hps, hpmImpl⟩ := CastMinMinMulOfNonnegTheory.valuationEqOne_2 hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : FieldPointAbsoluteValueStrictData L t => 1 - b.mvPolynomialIdentity N) =
      canonInProof N - (2 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => min 0 (logLeNatAbs (b.1 t)) := by
    funext b; simp only [canonInProof, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : SubmoduleColIdentityCondition ((2 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => min 0 (logLeNatAbs (b.1 t))) :=
    SubmoduleColIdentityCondition.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold GenElimCondition.overEqLift
  rw [h1, hM.vInProof.intermediateFieldGt hM.both hs h2s, hM.vInProof.smul 2 _ hps, hpmImpl]
  ring

end Arithmetic.FunctionFieldCurves.AutomorphismAge
