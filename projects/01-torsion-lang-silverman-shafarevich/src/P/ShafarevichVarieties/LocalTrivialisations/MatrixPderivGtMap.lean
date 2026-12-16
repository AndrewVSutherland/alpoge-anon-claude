import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace submonoidCondition_3
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem evalGt_6 {U : Set (E k)} {F : E k → addSubmonoidInProof N} (h : AnalyticOnNhdCoeffCondition U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem continuousOnCons {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (natAbsEqFactorial (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end submonoidCondition_3

theorem matrixPderivGtMap : SubmoduleZModSourceData → AddSubmonoidIdealCondition_2 → IsOpenHomeomorphCondition → IsOpenSourceCondition → SubmonoidCondition_7 → HomeomorphReflCondition → IsOpenCondition → ElimGtCondition_2 := by
  intro _ valuationLtOne_3 matrixInProof_6 finsuppAntidiagIffDegree pderivGt finrankIdentity_2 matrixIdentity_5 n N k d a b J _ U G Z ε evalEqZero_3 pj b0Impl Γ hΓ s hs
  subst b0Impl
  obtain ⟨e, γ, ho, caImpl⟩ := evalEqZero_3.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → EtaleCoordinatesSourceCondition_2 a (Z t) Γ' ∧ EtaleCoordinatesEvalCondition a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (valuationLtOne_3 n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (caImpl t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, topIdentity_2, isOpenInProof_34, injectiveIdentity, Φ, ratFuncEqTop, mv⟩ := matrixInProof_6 n N k d a 0 J U G Z ε evalEqZero_3 pj s hs
  obtain ⟨μ, mt, cbImpl⟩ := finsuppAntidiagIffDegree n N k d a 0 J U G Z ε evalEqZero_3 pj s O Φ isOpenInProof_34 topIdentity_2 injectiveIdentity mv
  have finrankEqProd := finrankIdentity_2 n a (E k) O Z ⟨s, topIdentity_2⟩ Φ Γ' ratFuncEqTop (fun t h => (h' t (injectiveIdentity h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, subfieldInProof_10⟩ := mv x s topIdentity_2
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (injectiveIdentity t.2)).2 (c t) _ _ (m.differentiableAtGtTop t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, topIdentity_2⟩ _ subfieldInProof_10).1
    rw [(m.eq ⟨s, topIdentity_2⟩ _ subfieldInProof_10).1] at ne
    have cd := submonoidCondition_3.continuousOnCons m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := submonoidCondition_3.evalGt_6 (ho l S) (fun t h => (caImpl t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => injectiveIdentity (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (natAbsEqFactorial (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.sourceInProof_4, m.differentiableAtGtTop, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨subfieldInProof_10, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (finrankEqProd.and (isOpenInProof_34.mem_nhds topIdentity_2))
  have hSurjectiveEqLinearMap : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', hSurjectiveEqLinearMap.trans injectiveIdentity, _, μ, (matrixIdentity_5 n _ (E k) O Z Φ μ mt).1 O' hSurjectiveEqLinearMap o', fun t h => cbImpl t (hSurjectiveEqLinearMap h), fun t =>
    (pderivGt n a _ _ _ _ _ (hΓ s hs) (hΓ t (injectiveIdentity (hSurjectiveEqLinearMap t.2)))).2 _ _ (h' s hs).1 (h' t (injectiveIdentity (hSurjectiveEqLinearMap t.2))).1 ((le t t.2).1 _)⟩

end ProjectiveVarieties.Hodge
