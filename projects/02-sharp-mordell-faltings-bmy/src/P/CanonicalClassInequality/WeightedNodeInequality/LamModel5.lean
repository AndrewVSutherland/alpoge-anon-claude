import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.LamCentre

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem lamModel_7 : DimConditionCountConditionCondition_4 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with matrixInProof_982
  obtain ⟨ddImpl, hdt, hdc, hlift⟩ := hE.lift
  have hMulBound_37 : ddImpl τ = 1 := by simp [matrixInProof_982, hdt, hdc]
  have inlInProof_57 : τ ≠ 0 := fun h => by simp [h] at hMulBound_37
  have hAlgebraMapDistinct_5 : algebraMap Ω F τ ≠ 0 := by simpa using inlInProof_57
  have hRingHomIdentity_7 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, hMulBound_37, map_one]
  have hKaehlerDifferentialIdentity : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have hMatrixIdentityEqAlgebraMap : matrixIdentity_10 E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [matrixIdentity_10, hRingHomIdentity_7, hKaehlerDifferentialIdentity]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.prodEqZero.integerInProof_3 L Ω F t hB E.X b S M hpre
  have hgen0 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have hcoImpl := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.parInProof L Ω F t hB E.X b S M hpre
  have hbase : matrixIdentity_10 E.a E.X.D (algebraMap Ω F τ) ∈ matrixIdentity_217 E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨hMatrixIdentityEqAlgebraMap ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.rangeBound := hP.sub hβ
    have hTopEqBy_15 : S.topInProof β ∈ S.rangeBound := by
      simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.hTopIdentity] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [EtaleCoordinates.gen, hn]
    have hgy : M.gen E.X (S.topInProof β) = M.par (S.topInProof β) / E.X.D (M.par (S.topInProof β)) := by simp [EtaleCoordinates.gen, hTopEqBy_15]
    have evalEvalInProof_15 := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.topInProof β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hDx : E.X.D (M.par β) ≠ 0 := fun h => hgen0 β (by rw [hgx, h, div_zero])
    have hDy : E.X.D (M.par (S.topInProof β)) ≠ 0 := fun h => hgen0 (S.topInProof β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.topInProof β)) + M.par (S.topInProof β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.topInProof β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.topInProof β))) := by
      simp only [hF.jumpImpl β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have hL1Impl := hc.lift β
    have hL2 := hc.lift (S.topInProof β)
    have hyO : M.par (S.topInProof β) ∈ M.idealMvPowerSeries β := M.topIdentity_4 β ▸ (hpre.par (S.topInProof β)).1
    have hK := hc.keep β _ hyO
    rw [hA', evalEvalInProof_15] at hL2
    have v1 := hL1Impl.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have valuationLePow_5 : M.v (S.topInProof β).1 (M.par (S.topInProof β)) = 1 := (hcoImpl (S.topInProof β)).2.2.1
    have hidImpl : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.topInProof β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.topInProof β))) -
            E.a (M.par (S.topInProof β)) / E.X.D (M.par (S.topInProof β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.topInProof β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.topInProof β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.topInProof β)) / E.X.D (M.par (S.topInProof β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.topInProof β).1, hidImpl]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, valuationLePow_5, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with gam_3
    have hg0 : g ≠ 0 := hgen0 β
    set T : Submodule V (F × F) := Submodule.span V (matrixIdentity_217 E d) with hT
    have hMatrixIdentityEqBy_2 : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • matrixIdentity_10 E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, hBefore⟩ := hd.base
      have := hMatrixIdentityEqBy_2 _ ⟨j, hj, hBefore⟩ z hz
      convert this using 1
      rw [hMatrixIdentityEqAlgebraMap]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.rangeBound
      · have hgen : g = p / E.X.D p := by simp [hgd, EtaleCoordinates.gen, hn, hp]
        rcases ArithmeticCondition_156.matrixIdentityIdentity_17 E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, hBefore⟩ := hd.node β hn
          simpa using hMatrixIdentityEqBy_2 _ ⟨j, hj, hBefore⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, hPowerSeriesIdentity_5, hAevalIdentity_23, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ hPowerSeriesIdentity_5)
        have hConstantCoeffEqZero : j.φ ≠ 0 := fun h => hAevalIdentity_23 (by simp [h])
        rw [ArithmeticCondition_156.genIdentity_23 E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) hAlgebraMapDistinct_5 hConstantCoeffEqZero hAevalIdentity_23
          (Algebra.smul_def _ _)]
        refine T.sub_mem (hMatrixIdentityEqBy_2 _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ hPowerSeriesIdentity_5) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have hInrIdentity_3 : matrixZMod E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [matrixZMod, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [gam_3]
        field_simp
      · field_simp
    rw [hInrIdentity_3]
    exact uMembership_7 g (fun s hs => aevalIdentityIffValuationBound g hs) hX

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
