import P.IntegralShimuraModels.IntegralAffineCharts.PolynomialIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.submoduleZMod_5
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion closure)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : FlipCondition D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : valuationSubringInProof p} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
open IsLocalRing
variable (A : W.FinFiniteDimensionalAlgebraicData H N) (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include A P
theorem evalEqZero_3 [Fact p.Prime] (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (cmp : IntermediateFieldGeneralType) (algebraizeAlgebraMap : RangeEtaleCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (evalEqFderiv : SubringCharZeroCondition) (subMembership : SubringSubCondition) {𝒢} (G : W.IsAlgClosedSubringCondition_2 N 𝒢) (L : PrimesPminLogPminData M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.CardSubMembershipCondition v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.Pt y (comapIffValuation_3 v ε) → ∃ a x, (δ a).PointOfChartSpecialization x y := by
  obtain ⟨S, r, le, -⟩ := subMembership D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := zeroMulIsHomogeneousOne mvPolynomialEval_4 cmp algebraizeAlgebraMap residueEqZero_2 evalEqFderiv (A.etaleLam j).1 r.etaleLam P.pr.1 v (fun _ _ φ => ∃ g, IntegralLieConnections.subsemiringDep (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, existsSubsemiringDepUnits h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.etaleLam.1, ⟨g, h.etaleLam.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.Pt y ((comapIffValuation_3 v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans sBound_4) (inf_le_right.trans (sBoundIsIntegralLe A.sBoundLeSupRightLe)))
  have polynomialMvPolynomial_3 : W.S j ⊔ coeffEqSupport W.F v.V.toSubring ≤ W.subringInProof_34 y v.V.toSubring := sup_le (fun a m => (subringIff_4 h.zModIff).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (powLeAdd_2 fun c m => (subringIff_4 h.zModIff).2 ⟨_, m, A.algebraMapMemSubring h.zModIff c⟩)
  obtain ⟨ε', t⟩ := existsOneMemInclusion (S := S) v fun a m =>
    have e := polynomialIdentityEqResidue_2 h.zModIff ⟨a, A.topBound_7 h.zModIff h.le (sBoundIsIntegralLe (sup_le_sup_left (algebraicNumbersAlgebraMapLe le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (subringIff_4 h.zModIff).1 (polynomialMvPolynomial_3 n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem placeInlInr (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (cmp : IntermediateFieldGeneralType) (algebraizeAlgebraMap : RangeEtaleCondition) (push : DimEvalCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (evalEqFderiv : SubringCharZeroCondition) (pt : SubmoduleCondition_6) (subMembership : SubringSubCondition) : SubringCoprimeCondition := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => existsSubringToSubring A P, fun M j S h ε y R _ φ g x c t etaleLam is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((etaleIff A mvPolynomialEval_4 φ).2 etaleLam) p _ _ _ φ _ _ x ε P.pr.1 h.etaleLam inferInstance (zModMembership v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ existsSubsemiringDepUnits is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using evalEqZero_3 A P mvPolynomialEval_4 cmp algebraizeAlgebraMap residueEqZero_2 evalEqFderiv subMembership G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := existsSubringToSubring A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).PointOfChartSpecialization x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ etaleLam e1 e2 using fun a => existsMatrixTrace A mvPolynomialEval_4 (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (evalEqFderiv _ _ _ φ etaleLam).2 (((maximalIdeal v.V).comap (kV A v.V)).map (codRestrictDual A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := polynomialIdentity A P mvPolynomialEval_4 residueEqZero_2 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, ringHomSubtypeEq_2 t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end PureShimura.IntegralAffineCharts.submoduleZMod_5
