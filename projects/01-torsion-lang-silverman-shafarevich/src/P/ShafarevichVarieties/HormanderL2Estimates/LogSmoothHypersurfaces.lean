import P.ShafarevichVarieties.HormanderL2Estimates.FramesData
import P.ShafarevichVarieties.HormanderL2Estimates.DerivationLeibnizInv
import P.ShafarevichVarieties.RegularPluriforms.IsHomogeneousIdentity
import P.ShafarevichVarieties.HormanderL2Estimates.Chart
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces Arithmetic Arithmetic.Hyperbolic

namespace ProjectiveVarieties.B

theorem logSmoothHypersurfaces : Log.CharZeroModelCondition → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → CharZeroAdjoinCondition_4 := by
  intro lm uniformPointsSucc k E _ _ _ _ T t evalEqSuccAbove
  have fg : (⊤ : IntermediateField k E).FG := evalEqSuccAbove ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := ProjectiveVarieties.ExistsEquivFinIsTranscendenceBasisTheory.valuationEqOne_4 fg
  obtain ⟨M, x, x0, bddSigmaLe, mulIdentity_50, sqrtInProof_3, sumEqSub⟩ := EvalMonomialProdPUnitTheory.rangeIdentity_5 t evalEqSuccAbove
  obtain ⟨δ, hδ⟩ := (uniformPointsSucc k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, bddSigmaLe, mulIdentity_50⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (bddSigmaLe 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.chartImpl b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s comapIffValuation using fun b => aLeCard.mvPolynomialLeFinrank (A := Y.chartImpl b) (P := fun σ => EvalMonomialProdPUnitTheory.DerivationMatrixCondition δ (fun i => Y.x i / Y.x b) (Y.chartImpl b) σ) fun q u => by
    obtain ⟨z, a, l, z1Impl, z2Impl, -⟩ := h b q u
    exact EvalMonomialProdPUnitTheory.isOpenMemTarget (γ := fun i => Y.x i / Y.x b) (A := Y.chartImpl b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (aLeCard.aevalElim Y.adjoin_x Y.x_zero (Y.x_ne b)) hδ q (fun i => (z1Impl i).1) z2Impl
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.chartImpl ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o isoInProof => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, addBound, zMod_4⟩ := EvalMonomialProdPUnitTheory.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.chartImpl ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, FderivFstVolumeMeasurePreservingTheory.valuationEqOne_4 (uniformPointsSucc k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨addBound _ (d3 ν i).1, addBound _ (d3 ν i).2.1, zMod_4 _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := sqrtInProof_3 a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (bddSigmaLe (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := aLeCard.valuationLtOne_21 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := comapIffValuation b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => EvalMonomialProdPUnitTheory.intermediateFieldGt O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (sumEqSub (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => isoInProof g

end ProjectiveVarieties.B
