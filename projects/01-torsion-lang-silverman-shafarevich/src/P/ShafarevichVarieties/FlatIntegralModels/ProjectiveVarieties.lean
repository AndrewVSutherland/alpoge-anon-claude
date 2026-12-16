import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.JacobianCriterion.MulBoundCanMap
import P.ShafarevichVarieties.FlatIntegralModels.SMemEval
import P.ShafarevichVarieties.FlatIntegralModels.MemOfPowMemMemOrMem

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem ProjectiveVarieties.D.projectiveVarieties_33 : ProjectiveVarieties.D.SmoothHypersurfacesBGtSummandData → ProjectiveVarieties.D.IsPrimeIsHomogeneousCondition → ProjectiveVarieties.D.IsCompactDomainCondition → ProjectiveVarieties.D.IdealIsSmoothCondition → ProjectiveVarieties.D.IsHomogeneousInrBoundCondition := by
  intro o addBound_2 pr traceEqZero N n d a b K _ _ O I m s q G hG rk monoMvPolynomial
  have constantCoeffEqAdd := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, pXImpl, E, c⟩ := addBound_2 N n d a b K O I m s
  refine LieVanishingIdealCondition.sMemEval p0 (fun f h => (constantCoeffEqAdd N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c constantCoeffEqAdd o.gen o.cramer o.globalInProof_5 o.closure m
    (W.ContainsSpecialLinearModelCondition.isPrimeIdentity constantCoeffEqAdd m) pXImpl G hG nN monoMvPolynomial rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [hPowEqLtOfLtOfLe.isRelPrimeAlgebraMap o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [formallySmoothIsLocalRing, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have b1Impl := fun J => ((constantCoeffEqAdd N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (traceEqZero N n k _ ((I.comap (map O.subtype)).map (map φ)) (toAffinePoint φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (monoMvPolynomial.le ((constantCoeffEqAdd N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (b1Impl _ F ψ x).1.1 ⟨x0, h⟩
      rw [(b1Impl _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (b1Impl _ F ψ x).1.2 (monoMvPolynomial ▸ ((constantCoeffEqAdd N O _).2.2.2.1 F _ x).1.2 ((b1Impl _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((constantCoeffEqAdd N _ _).2.2.2.1 k' φ' x').1.2 ((((constantCoeffEqAdd N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
