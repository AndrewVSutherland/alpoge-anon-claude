import P.TranscendenceValuations.DualDerivationBases.RepHomogeneousComponent
set_option autoImplicit false

namespace UniformBoundedness.MatrixMvPolynomialCondition_3
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData} {ι : Type}

theorem repEqAeval_2 (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι AlgebraicClosureCarrier) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := coeffIdentity_198 (R := σ.I → AlgebraicClosureCarrier) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.aIdentity_12 _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.repIdentity_5 (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.aIdentity_12 (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) _ G).trans ?_
    rw [e2]; rfl
theorem repEqAeval_4 (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι AlgebraicClosureCarrier, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => coeffIdentity_198 g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, repEqAeval_2 g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.repEqZero_2.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem repIdentity_23 (D : submoduleInProof_22 σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (eNNRealIdentity D.F z j) i) = eNNRealIdentity (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => repEqAeval_2 (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.isHomogeneousInProof_7 i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem repIdentity_18 [Finite ι] (z : σ.I → ι → AlgebraicClosureCarrier) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → AlgebraicClosureCarrier) : σ.Q), (eventually_all.2 fun j => σ.repIdentity_4 fun i => z i j).mono fun _ => funext⟩
theorem repIff_3 [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → AlgebraicClosureCarrier), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ colLeSpan σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => repEqAeval_4 g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.algebraMapNeZero_4 h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.repIff (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.repEqZero_2).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.repIff (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem repMembership (D : submoduleInProof_22 σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → AlgebraicClosureCarrier), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ colLeSpan σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, eNNRealIdentity (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := repIff_3 D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := repIdentity_18 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, pushIdentity_2 D.maps v.2⟩).and (repIdentity_23 D w)))).exists
  rw [q4Impl, q2Impl] at q3Impl
  exact q1Impl fun _ => q3Impl
theorem repDistinct (D : submoduleInProof_22 σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → AlgebraicClosureCarrier) → ℝ)
    (hs : ∀ i (c : AlgebraicClosureCarrier) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ colLeSpan σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (eNNRealIdentity D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := repMembership D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (eNNRealIdentity (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (eNNRealIdentity (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, k1Impl, k2Impl⟩ := (Finset.range n).exists_max_image (fun k => h i ((eNNRealIdentity (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, k2Impl 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (eNNRealIdentity (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 k1Impl)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact k2Impl m (Finset.mem_range.2 l)
    · exact k2Impl _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := repIdentity_18 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, repIdentity_23 D w] with i q1Impl q2Impl q3Impl
  rw [q3Impl, q2Impl]
  exact q1Impl.2

end
end UniformBoundedness.MatrixMvPolynomialCondition_3
