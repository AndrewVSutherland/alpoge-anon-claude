import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

theorem aMemP {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem finiteDimensionalAlgebraMap {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have hEvalIdentity_8 : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have hCoordIdentity_2 : ι x = φ := rfl
  have hSubtypeIdentity_5 : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, hEvalIdentity_8⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, hEvalIdentity_8⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← hSubtypeIdentity_5, ← map_pow, hy, ← aeval_algHom_apply, hCoordIdentity_2]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have hmapImpl : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, hCoordIdentity_2, hSubtypeIdentity_5] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have hIntermediateFieldIdentity_33 := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, hEvalIdentity_8⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (hmapImpl f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have hallImpl : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, hEvalIdentity_8⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (hmapImpl z))
    have hWMemM : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 hWMemM
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => hallImpl z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem leftNeZeroOfMulRightNeZeroOfMul_3 : GcdConditionCondition := by
  intro b existsSubalgebra_2 powerSeriesEqTeichmuller inlInrAbel cardIdentity_17 κ K K' _ _ _ _ _ _ _ n t x y perfectFieldIsLocalRing hn hnd hH
  have h6Impl : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : AlgebraMapRangeCondition κ K 2 := b.orderInProof_15 κ K 2 (finsuppMembership t) x y ((b.orderInProof_2 κ t h6Impl).1 ht) hH
  obtain ⟨⟨i, j, hdivImpl, hoff⟩, q, ⟨s, hs⟩, hq0Impl, hq1Impl⟩ := cardIdentity_17 κ K t x y hnd hH
  set f := valuationIdentity_6 (algebraMap κ K t) x y with hf
  have hn0Impl : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, castGt_2, hDepGt, hCastGt⟩ := hdivImpl
    have rEqZero : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have listHeightLog : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact rEqZero (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have hordImpl : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have hOrder_16 := hordImpl j
    have hoi := hordImpl i
    rw [castGt_2] at hOrder_16
    rw [hif] at hoi
    push_cast at hOrder_16 hoi
    set succLeRfl := (j h).order
    set sumMemMulCommMem := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast hn0Impl
    have hDistStrictBound : (0 : ℤ) < d := by exact_mod_cast hd
    have hOrder_8 : (d : ℤ) < n := by exact_mod_cast hdn
    have hMulIdentity_289 : (n : ℤ) * succLeRfl = -4 * d := by linarith
    have hMulIdentity_532 : (n : ℤ) * sumMemMulCommMem = 4 * d := by linarith
    have hsum : sumMemMulCommMem = -succLeRfl := by
      have : (n : ℤ) * (sumMemMulCommMem + succLeRfl) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : succLeRfl < 0 := by nlinarith
    have hgt : -4 < succLeRfl := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi hPj
      refine ⟨aMemP P h (2 * n) (by omega) ?_,
        aMemP P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (hDepGt P hP hPi hPj) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (hCastGt P hP hPi hPj) _
    have hPL := (b.haveIPrime κ K 2 i hK hi1).2
    have hByIdentity_699 : ValuationSubringAlgebraMapCondition j h := by
      intro P hP hPj
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi hPj).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h hByIdentity_699
    have h3 : succLeRfl = -3 := by omega
    have hg : ValuationSubringAlgebraMapCondition j (f * h⁻¹) := by
      intro P hP hPj
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (hDepGt P hP hPi hPj) (hPf P hP hPi hPj).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero rEqZero (inv_ne_zero listHeightLog)))
          ((map_ne_zero i).2 listHeightLog)
        rw [← map_mul, inv_mul_cancel_right₀ listHeightLog, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero rEqZero (inv_ne_zero listHeightLog)))
      ((map_ne_zero j).2 listHeightLog)
    rw [← map_mul, inv_mul_cancel_right₀ listHeightLog, castGt_2] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', hOneNeZeroOnePow, -, -⟩ := powerSeriesEqTeichmuller κ K K' n f w q 1 hn hw one_ne_zero hq0Impl (by rw [hq1Impl, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [hOneNeZeroOnePow, hs]⟩
    have hfd := finiteDimensionalAlgebraMap (finsuppMembership t) x y f w n hn0Impl hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := existsSubalgebra_2 κ K' (algebraMap K K' x) j' hfd hunif
    have he := inlInrAbel κ K K' 2 g' n 4 f w i j perfectFieldIsLocalRing hn hK hdivImpl hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end Arithmetic.MilnorWood.SharpnessExamples
