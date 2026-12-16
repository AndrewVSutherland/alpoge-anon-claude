import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem constantZeroElimMonoGt : AnalyticAtData → ∀ N n d : ℕ, ∃ u u' : ℕ,
    DataCondition fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → submoduleResidueField.integralIdentityIdentity_2 J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, constantZeroImpl, hB⟩ := o.hMap_43 n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.hMap_69 σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ elimMono hg y hy j v R ρ R1Impl ackBound_4 hR hρ => ?_⟩
  have intermediateFieldFrame : 0 ≤ R := zero_le_one.trans R1Impl
  rcases ackBound_4.eq_or_lt with rfl | ackBound_4
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.aLeCard _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : submonoidInProof_2 σ.n) (ε : X.M → FlipCondition σ.N), t ∈ U → AddSubmonoidFormIsHomogeneousData σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.aLeCard _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ patchInProof_2 using ex
  choose μ hμ using fun i => (o.submoduleZMod_5.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.submoduleZMod_5.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ patchInProof_2 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, hValuePos_4⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, pMemIdeal⟩ := o.ContainsSpecialLinearCondition_4 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (patchInProof_2 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, derivationGtGt, -, Φ, μ', mt, arithmeticOrder_2, -⟩ := o.hasSumTerm σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) pMemIdeal fr fun i => ⟨o.hMap_21 σ J J' p U G G' P hc G₁ g f₁ elimMono hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (patchInProof_2 y hy) mp pMemIdeal.1 (hμ i) (hν i), by
      rw [← (o.OfFunCondition _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.Vleft _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, derivationGtGt⟩).2.1 (v i))
        ((o.submoduleZMod_5.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (arithmeticOrder_2 y derivationGtGt (v i) _ (hμ i))]
      exact o.depCondition_4 _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y derivationGtGt _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (patchInProof_2 y hy) (hν i) R1Impl ackBound_4 (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have instValuationSubringMax : ∀ β : Fin (D.K (G' y)).finrankLeMinpoly → ℂ, detIdentity β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : valuationBound_10 D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).idealInclusion b [] (D.Ω (G' y) (P y)))) :=
    (hValuePos_4 (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : valuationBound_10 D.ϑ G' P y v = _ := hValuePos_4 (P y) j _ μ hμ
  rw [instValuationSubringMax, instValuationSubringMax, ← e0, ← e1, ← mul_pow] at key
  have k2Impl := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine k2Impl.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end ProjectiveVarieties.Hodge
