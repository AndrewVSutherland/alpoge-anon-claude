import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.ModelEmbZetaZetaData
import P.SiegelModularVarieties.UniformizingMaps.HconnAnalyticAtSnd
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem overMvPolynomial_3 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem evalBoundInProof_2 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem isAlgebraicAdjoin_3 {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem aMemAlgebraicClosure {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem denseInProof_14 {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := aMemAlgebraicClosure hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
    (fun n => by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      exact add_mem (by split_ifs <;> simp) (by split_ifs <;> simp)) (by simp)
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨p + q * I, ?_, add_mem (SubfieldClass.ratCast_mem K p) (mul_mem (SubfieldClass.ratCast_mem K q) hI)⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_self, add_zero,
    sub_im, add_im, mul_im, zero_add]
  linarith

theorem mvPolynomialIdentity_2 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem derivEqFderiv {G : ℕ} {ψ : submoduleInProof_9 G → ℂ} {v : submoduleInProof_9 G} (h : DifferentiableAt ℂ ψ v) (Δ : Pt G) :
    deriv (fun t : ℂ => ψ (isTranscendenceBasisEqTrdeg (sym v + t • Δ))) 0 = fderiv ℂ ψ v (isTranscendenceBasisEqTrdeg Δ) := by
  have h1 : ∀ t : ℂ, isTranscendenceBasisEqTrdeg (sym v + t • Δ) = v + t • isTranscendenceBasisEqTrdeg Δ := fun t => by
    conv_rhs => rw [← symEqV v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • isTranscendenceBasisEqTrdeg Δ) (isTranscendenceBasisEqTrdeg Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (isTranscendenceBasisEqTrdeg Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem subringIdentityEqZero_4 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • subringIdentity c i a = matrixInProof_35 ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, matrixIdentity_236, Finset.sum_mul]
  simp only [subringIdentity, Matrix.smul_mul]

theorem subringIdentityMembership_2 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : AnalyticOnNhdMatrixCondition ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : SubmoduleCondition_10 c a) (h2 : SubmoduleSubmonoidMatrixCondition_5 (Submodule.span ℂ (Set.range fun i => subringIdentity c i a)))
    (h3 : ∀ w ∈ D, ∀ j, subringIdentity c j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a)) :
    (∀ i, subringIdentity (fun w => A * c w) i a = A * subringIdentity c i a * A⁻¹) ∧ SubmoduleCondition_10 (fun w => A * c w) a ∧
      SubmoduleSubmonoidMatrixCondition_5 (Submodule.span ℂ (Set.range fun i => subringIdentity (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, subringIdentity (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, subringIdentity (fun w => A * c w) i w = A * subringIdentity c i w * A⁻¹ := fun w hw i => by
    simp only [subringIdentity, matrixIdentity_258 A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => subringIdentity (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => subringIdentity c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 p3Impl => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [p3Impl, hD.mem_nhds ha] with w hw hDerivativeEqPos z hz
    exact hw z (by rw [matrixIdentity_258 A fun i j => hc i j w hDerivativeEqPos, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem csSupLeSubfieldLe {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    sSupAlgebraicIndependent K (fun k => x k / x c₀) ≤ finrankLeMinpoly K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem countableBound (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.AlgebraicNumbersImpl ≤ k ∧ s ⊆ k := by
  have h1 : ((F.AlgebraicNumbersImpl : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.AlgebraicNumbersImpl ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem derivationLeArithmeticAction (l2Impl : TendstoFilterCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (charZeroSymplecticGroup : CharZeroSymplecticGroupCondition) (symInProof_5 : LieIntegralBoundCondition) (symInProof_7 : SubDerivationCondition) (symInProof_6 : LieSubmoduleSubmoduleCondition_4) (symInProof_8 : IsOpenIsConnectedCondition_5) (germ : LieMvPolynomialCondition_2)
    (least : SubmoduleSubmoduleLieCondition) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (inrIdentitySubmodule (g + r) d e)} {Γ Λ : Subgroup (submoduleAddSubmonoid (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : MvPolynomialSubgroupConnToCData h S Γ)
    (hn : SubgroupLieSubmoduleSubmoduleToCData ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, baseVarInProof γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → ZModTailDistSigData (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : Pt (g + r)} (hq : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₁)
    (hinImpl : ∀ w ∈ D, sym (σ w).1 ∈ fixedFieldMemIcc Λ (OptimalSubvarieties.submoduleSubmodule 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ hAckBound_7, numberFieldHeight (derivationInProof γ.1) 𝔩 hAckBound_7 ∧ hAckBound_7 ≤ 𝔮 ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, mapMatrixIdentity_2 (derivationInProof γ.1) := fun γ hγ => ((charZeroSymplecticGroup g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : submoduleAddSubmonoid (g + r), arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := fun γ => funext ((l2Impl _).1 γ.1)
  have htrImpl : ∀ γ ∈ Λ, ∃ lieInProof_139, numberFieldHeight (derivationInProof γ.1) 𝔮 lieInProof_139 ∧ OptimalSubvarieties.SubSubmoduleCondition lieInProof_139 (arithmeticActionImpl γ.1 T₁) ∧ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl γ.1 T₁) ∧
      arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔮 T₁ = OptimalSubvarieties.submoduleSubmodule lieInProof_139 (arithmeticActionImpl γ.1 T₁) := fun γ hγ => by
    obtain ⟨lieInProof_139, hC⟩ := (mulVecLinArithmeticAction _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨k1Impl, k2Impl, k3, -⟩ := ((symInProof_7 g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨lieInProof_139, hC, k1Impl (((symInProof_5 g r).2.2 _ hq.1).2.2.1 _ hq).1, k2Impl hq, k3⟩
  have : Countable (matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := symInProof_8 g r d D (fun w => sym (σ w).1)
    ((fun γ : submoduleAddSubmonoid (g + r) => arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => analyticAtGtSym (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨lieInProof_139, -, k1Impl, -, k3⟩ := htrImpl γ hγ
      exact ⟨lieInProof_139, _, k1Impl, k3⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := hinImpl w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨lieInProof_139, hC, k1Impl, k2Impl, k3⟩ := htrImpl γ hγ
  beta_reduce at hX
  rw [k3] at hX
  have h1 := (germ g r lieInProof_139 _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ lieInProof_139 (by
    rw [((symInProof_6 g r _ _ k1Impl).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨hAckBound_7, hC'⟩ := (mulVecLinArithmeticAction _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : submoduleAddSubmonoid (g + r)) A, derivationInProof δ.1 * (derivationInProof δ⁻¹.1 * A * (derivationInProof δ⁻¹.1)⁻¹) * (derivationInProof δ.1)⁻¹ = A := fun δ A => by
    rw [mulEqOne_9, mulEqOne_9, inv_inv]
    simp only [← Matrix.mul_assoc, derivationEqOne, Matrix.one_mul]
    rw [Matrix.mul_assoc, derivationEqOne, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', hAckBound_7, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((symInProof_7 g r _ (hpq _ hγ')).2.2.2 lieInProof_139 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, k2Impl.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 k2Impl.2.2

end OptimalSubvarieties.UniformizingMaps
