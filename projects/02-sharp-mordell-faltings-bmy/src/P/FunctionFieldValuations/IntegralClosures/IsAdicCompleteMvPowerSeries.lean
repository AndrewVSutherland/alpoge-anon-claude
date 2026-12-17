import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open CategoryTheory AlgebraicGeometry SmoothCurve

namespace DivDivDivCommToSubringInjectiveTheory

theorem evalLePow {L : Type} [Field L] {C : Subring L} {x y : L} (h : SubringCondition_4 C x) (h' : SubringCondition_4 C y) :
    SubringCondition_4 C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem finsuppMembership (h : DescendProjectiveData) {m : ℕ} (σ : LocLocValuationIdentitySourceData m) : ∃ Φ : WeilFamily, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.Split E m),
    σ.SrcCompatAevalIffTgtData E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing (τ.y j).valuationLtOne_4} →
      ∃ w, Φ.HasHeight Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.projectiveInProof_6 σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.projectiveInProof σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, chartImpl, hc⟩ := h.projectiveInProof_2 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, etaleLam, eqn, hf, supp⟩ := h.projectiveInProof_3 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨reduceInProof, n, n', s, r, presImpl⟩ := h.projectiveInProof_4 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := evalLePow (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, chartImpl⟩, Z, z, f, eqn⟩, n, n', s, r, 16, reduceInProof, by norm_num, presImpl⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.projectiveInProof_5 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := presImpl ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (NodalFamilyLemmas.nodalFamilyFacts.restrictInProof_111 _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (NodalFamilyLemmas.nodalFamilyFacts.restrictInProof_111 _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := submoduleSubfield_10.dimensionInProof_2 E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end DivDivDivCommToSubringInjectiveTheory

theorem isAdicCompleteMvPowerSeries_2 (h : DescendProjectiveData) : SmoothCurve.Complete := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.specIdentity g m hyp
  choose Φ hΦ using fun i => DivDivDivCommToSubringInjectiveTheory.finsuppMembership h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end Arithmetic.FunctionFieldValuations
