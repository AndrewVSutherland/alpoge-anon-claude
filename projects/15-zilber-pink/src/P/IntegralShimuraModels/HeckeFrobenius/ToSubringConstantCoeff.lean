import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation
import P.IntegralShimuraModels.IntegralExpansions.ComapSubmodule
import P.IntegralShimuraModels.HeckeFrobenius.SubringMvPowerSeries
set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.distLeAdd.T
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem vMembership_2 (h : m.Pt V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.xMemO (T.ev x : T.R →+* ℂ) V (m.vMembership h.1) (m.valuationBound_12.1 a).2
theorem cenImpl (h : m.Pt V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.aevalIdentity_2 V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := valuationLtOne_4 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.vMembership h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem depIdentityEq (h : m.Pt V x) (v : V.valuation t.1 = 1) : m.Pt V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.z1Impl i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.matrixDegree c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem fixedFieldMemIcc (K : intermediateFieldAlgebraicClosure m V Δ) (h : m.Pt V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.Pt V (t • η • x) := depIdentityEq (((K η u).1.2 x).2 h) v
theorem mulSmulMulMem (h : AevalNormCondition V Δ x f) (u : η ∈ Δ) : AevalNormCondition V Δ x (T.ρ η f) := fun g k t v => by
  rw [smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem topMembership_3 (G : TwoFamGenSymData m V p) (c : m.κ →₀ ℕ) (I : toLexInProof m) : prodMemF m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.aevalMemDegree V c) (mul_mem (m.lamMembership V _) (m.topBound_5 (h.2.gen.1 I)))
theorem subringInProof_251 {σ : Type} (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) (h : ∀ i, subringInProof_21 V (τ (m.z i))) (a : f ∈ m.A V ⊤) : subringInProof_21 V (τ f) :=
  (coeffIff_12 (S := V.toSubring)).1 (m.powBoundInProof_5 (S := (subringMvPowerSeries_2 σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ subringMvPowerSeries_2 σ _ from τ.commutes c ▸ mapCMem k) (fun i => show τ _ ∈ subringMvPowerSeries_2 σ _ from coeffIff_12.2 (h i)) a)
theorem totalDegreeEqAeval (h : m.RationalPointInProof AlgebraicNumbersImpl x) (f : T.R) : T.ev x f ∈ AlgebraicNumbersImpl := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgebraicNumbersImpl := m.powBoundInProof_5 (S := AlgebraicNumbersImpl.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ AlgebraicNumbersImpl from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral AlgebraicNumbersImpl (T.ev x f) := (m.isIntegralInProof_2 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbersImpl fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem valuationStrictBound (constantCoeffEqAdd : GeneralTypeIsAlgebraicCondition) (G : TwoFamGenSymData m V p) (k : OverValuationCondition m V x I τ) (σ : matrixInProof_7 T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, subringInProof_21 V (σ (m.z (I b)))) (f : T.R) : (subringInProof_21 V (τ f) → subringInProof_21 V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, subringInProof_21 V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (coeffIff_12 (S := V.toSubring)).1 (sub_mem (coeffIff_12.2 (i b)) (mapCMem (k.1.1 _)))
  rw [constantCoeffEqAdd T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨coeffMemS V.toSubring z i', fun h b => ?_⟩
  rw [coeffIdentity_83 z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => submatrixIdentity_9 V (h a) (i' a _)
theorem submoduleMemSubring (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : matrixInProof_7 T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.matrixInProof_16 j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.gam, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.gam f) (τ : T.R →+* matrixInProof_9 T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* matrixInProof_9 T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, gamIdentity_3, inv_smul_smul]
  · change (T.gam f).eval₂ (τ : T.R →+* matrixInProof_9 T ℂ) _ = _
    rw [gamEqMonomial h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem algebraicIndependentEqZero (G : TwoFamGenSymData m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.aevalIdentity_2 V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.aevalIdentity_2 V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.algebraicIndependentIdentity
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine valuationLtOne_69 ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.zModIff u (k n) (polynomialMemS (w.toSubring.comap T.ι) (fun i => u.int (m.isIntegralInProof_41 (g i).2 (m.valuationBound_12.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => valuationLtOne_64 ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
