import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic

section Lemmas

variable {n : ℕ}

private lemma detIdentityNonneg_8 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma detIdentityIdentity_5 {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    detIdentity (fun i => d * v i) = ‖d‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, norm_mul, mul_pow, Finset.mul_sum]

private lemma differentiableGtMvPolynomial (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma polynomialIdentity_114 (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * polynomialMvPolynomial_8 (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have hcoImpl : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * polynomialMvPolynomial_8 (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [polynomialMvPolynomial_8, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [polynomialMvPolynomial_8]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [polynomialMvPolynomial_8, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, hcoImpl z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v hvImpl => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, hvImpl, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma indicatorGt_4 {X : Type} [TopologicalSpace X] [Nonempty X] (Z : UniformlyEncardCondition n)
    (e : X → Space n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.pts) {Ω : Set X}
    (mvPowerSeriesPderiv : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (Space n)) (σ : Space n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.DifferentiableOnCondition fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', hAllMemIcc⟩
  set σ : Space n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have hHrange_2 : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ hAllMemIcc ζ hζ)
  have cardInProof_127 : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => hHrange_2 ζ hζ)
  intro ζ hζ
  by_cases hCase_3 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := cardInProof_127.isOpen_inter_preimage hU' mvPowerSeriesPderiv.isOpen
    have hd := hH _ σ hO (cardInProof_127.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [hHrange_2 ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, hCase_3⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, hCase_3⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := cardInProof_127.isOpen_inter_preimage hU' mvPowerSeriesPderiv.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, hCase_3⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma subalgebraMetricIdentity_3 (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t (A * B) = subalgebraMetric ξ t A * subalgebraMetric ξ t B := by
  simp only [subalgebraMetric, Polynomial.eval₂_mul]

private lemma polynomialEqMvPolynomial_2 (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    subalgebraMetric ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [subalgebraMetric, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma valueEqZero_1487 {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  unfold MvPolynomialAevalCondition.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma mulIdentity_558 {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold MvPolynomialAevalCondition.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma powIdentity_675 {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, mulIdentity_558 φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem pointsHrange : SubalgebraConditionCondition_18 := by
  intro rankLePow toSubringLocalRing points k K _ _ _ _ n ξ t Δ Z hZImpl Ω mvPowerSeriesPderiv h hmodImpl hNeInProof
  obtain ⟨hembImpl, hrange, hΔ, hvalImpl, logHeightLeFinrank⟩ := points k K n ξ t Δ Z hZImpl
  obtain ⟨φ₀, hHrange_6, hφ₀⟩ := hNeInProof
  have : Nonempty (MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) := ⟨φ₀⟩
  set e : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) → Space n × ℂ := fun φ => (φ.inlIdentity ξ, φ.val t) with measurableEquivPiFinSuccAbove
  have hinj : Function.Injective e := hembImpl.injective
  have hdisc : Z.metricStrictBound = MvPolynomial.map (algebraMap k ℂ) Δ := hZImpl.1
  have hpts : ∀ φ, e φ ∈ Z.pts := fun φ => hrange ▸ mem_range_self φ
  have hMvPolynomialDistinct_6 : ∀ φ, MvPolynomial.eval (e φ).1 Z.metricStrictBound ≠ 0 := fun φ => (hpts φ).2
  have hAevalEqInr : MvPolynomial.aeval ξ Δ ∈ subalgebraInProof_43 ξ t Δ := by
    simpa [polynomialEqMvPolynomial_2] using (hvalImpl (Polynomial.C Δ)).1
  have hδ : ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.metricStrictBound := by
    intro φ
    have h1 := (hvalImpl (Polynomial.C Δ)).2 φ
    rw [polynomialEqMvPolynomial_2] at h1
    rw [h1, hdisc]
    simp [derivationInProof_2, polynomialMvPolynomial_8, e]
  obtain ⟨e₀, he₀⟩ := rankLePow n Z
  obtain ⟨t2SpaceInProof_4, a, C, hC⟩ := hmodImpl
  set H₀ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ a * h φ with memSpanPair
  set H : Space n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have hHe : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have hByIdentity_560 : Z.DifferentiableOnCondition H := by
    refine indicatorGt_4 Z e hembImpl hrange mvPowerSeriesPderiv H₀ fun O σ hO hσ hValuationLeOneIffIdentity => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      t2SpaceInProof_4 O σ ⟨hO, hσ, fun ζ hζ => ⟨(hValuationLeOneIffIdentity ζ hζ).1, (hValuationLeOneIffIdentity ζ hζ).2⟩⟩
    refine (((differentiableGtMvPolynomial Z.metricStrictBound).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (hValuationLeOneIffIdentity ζ hζ).2]
    rfl
  have hPtsEqBy_2 : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.pts, ‖H p‖ ≤ B * (1 + detIdentity p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + detIdentity (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := detIdentityNonneg_8 (e φ).1
      positivity
    rw [hHe]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H hByIdentity_560 hPtsEqBy_2
  obtain ⟨N, c, F, hc, modMonomialInProof⟩ := polynomialIdentity_114 k S
  have hsum : ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ), ∑ i, c i * φ.val (subalgebraMetric ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (hpts φ)
    rw [hHe] at h1
    rw [← h1, modMonomialInProof]
    simp only [derivationInProof_2, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hvalImpl (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, subalgebraMetric ξ t (F i) ≠ 0 := by
    by_contra! hallImpl
    have h1 := hsum φ₀
    have hHrange_5 : φ₀ ∈ Ω := hHrange_6
    rw [Set.indicator_of_mem hHrange_5, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.metricStrictBound ^ a * h φ₀ from rfl] at h1
    simp only [hallImpl, valueEqZero_1487, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (hMvPolynomialDistinct_6 φ₀)) (mul_ne_zero (pow_ne_zero _ (hMvPolynomialDistinct_6 φ₀)) hφ₀) h1.symm
  refine ⟨subalgebraMetric ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨SubringCoeffCondition, hSMembership_2⟩, hG⟩ := ((logHeightLeFinrank s hs).and (eventually_all.2 fun j => logHeightLeFinrank (g j) (hg j))).exists
  choose G hG using hG
  have hFInProof_2 : ∀ i, subalgebraMetric ξ t (F i * SubringCoeffCondition) = subalgebraMetric ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [subalgebraMetricIdentity_3, hSMembership_2]
  have hFInProof_4 : ∀ j, subalgebraMetric ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [subalgebraMetricIdentity_3, polynomialEqMvPolynomial_2, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.pts, ‖∑ i, c i * derivationInProof_2 (polynomialMvPolynomial_8 (F i * SubringCoeffCondition)) p‖ ^ 2 ≤
      max B 0 * detIdentity fun j => derivationInProof_2 (polynomialMvPolynomial_8 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * derivationInProof_2 (polynomialMvPolynomial_8 (F i * SubringCoeffCondition)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hvalImpl (F i * SubringCoeffCondition)).2 φ, hFInProof_2, mulIdentity_558 φ (hvalImpl (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hAevalEqInr m) hs),
        powIdentity_675 φ hAevalEqInr hs, hδ, mul_assoc]
    have hR : (fun j => derivationInProof_2 (polynomialMvPolynomial_8 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (hvalImpl _).2 φ, hFInProof_4, powIdentity_675 φ hAevalEqInr (hg j), hδ]
    rw [hL, hR, detIdentityIdentity_5]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.metricStrictBound ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * detIdentity (φ.inlIdentity g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (detIdentityNonneg_8 _))) hpos
        _ = _ := by rw [show detIdentity (φ.inlIdentity g) = detIdentity fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (detIdentityNonneg_8 _))
  have hD := toSubringLocalRing k K ι (Fin N) n ξ t Δ Z c (fun i => F i * SubringCoeffCondition)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) hZImpl hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [hFInProof_2, hFInProof_4] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : subalgebraMetric ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      subalgebraMetric ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end Arithmetic.MilnorWood.CoversAndRothBounds
