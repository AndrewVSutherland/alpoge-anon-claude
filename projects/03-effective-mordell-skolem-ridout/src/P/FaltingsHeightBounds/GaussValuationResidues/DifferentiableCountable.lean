module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.MvPolynomialSupportCondition
public import P.FaltingsHeightBounds.GaussValuationExtensions.Isomorphic

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.FilterCondition
open MvPolynomial Filter Topology

theorem valueEqZero_927 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (hNeInProof : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hNeInProof
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have logHeightLeFinrank : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) logHeightLeFinrank
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem valueNeZero_424 {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU hNeInProof
    by_contra hc
    exact h (valueEqZero_927 (hf k) hU hNeInProof fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem differentiableGtAeval {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι AlgebraicClosureCarrier) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra AlgebraicClosureCarrier ℂ]

theorem countableInProof_18 : Countable AlgebraicClosureCarrier :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans (by simp))

theorem countableMvPolynomial_2 {σ : Type} [Countable σ] : Countable (MvPolynomial σ AlgebraicClosureCarrier) := by
  haveI := countableInProof_18
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem yEqFinsupp {E σ : Type} [Field E] [Algebra AlgebraicClosureCarrier E] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ AlgebraicClosureCarrier, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem bIdentity_22 {σ : Type} [Algebra AlgebraicClosureCarrier ℂ] (φ : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem countableInProof_5 {E σ : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ AlgebraicClosureCarrier) := countableMvPolynomial_2
  refine Function.Surjective.countable
    (f := fun natDegreeEqEval : MvPolynomial σ AlgebraicClosureCarrier × MvPolynomial σ AlgebraicClosureCarrier => aeval x natDegreeEqEval.1 / aeval x natDegreeEqEval.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := yEqFinsupp x hx y
  exact ⟨(P, Q), rfl⟩

theorem aevalIdentity_263 [Algebra AlgebraicClosureCarrier ℂ] {E σ : Type} [Field E] [Algebra AlgebraicClosureCarrier E] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) = ⊤) (φ : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[AlgebraicClosureCarrier] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] E)
  let e : MvPolynomial σ AlgebraicClosureCarrier ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ AlgebraicClosureCarrier ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ AlgebraicClosureCarrier ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ AlgebraicClosureCarrier ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ AlgebraicClosureCarrier ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := yEqFinsupp x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have logHeightLeFinrank : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, logHeightLeFinrank⟩
  have := logHeightLeFinrank (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap AlgebraicClosureCarrier ℂ a from φ.commutes a] at this
  exact this

theorem totalDegreeBound_20 {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : univFilter_21 β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra AlgebraicClosureCarrier ℂ] {g M : ℕ}

def expInProof_61 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × CharZeroDerivationRankGermData g M) : ℂ :=
  expInProof_2 M τ (w p.1) p.2

def MvPolynomialAevalCondition_35 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, (∀ w, aeval (expInProof_61 M τ w) Q = 0) ∨
    aeval (expInProof_61 M τ z) Q ≠ 0

def expInProof_10 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) : ℂ :=
  expInProof_2 M τ w c / expInProof_2 M τ w (arithmeticAbelianHeights_5 hM)

theorem residualInProof {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : CharZeroDerivationRankGermData g M, Differentiable ℂ fun z => expInProof_2 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), MvPolynomialAevalCondition_35 M τ z := by
  haveI : Countable (MvPolynomial (J × CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) := countableMvPolynomial_2
  have hp : ∀ p : J × CharZeroDerivationRankGermData g M, Differentiable ℂ fun w : J → Fin g → ℂ => expInProof_61 M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact valueNeZero_424 (fun Q w => aeval (expInProof_61 M τ w) Q) fun Q =>
    differentiableGtAeval (X := J → Fin g → ℂ) (fun p w => expInProof_61 M τ w p) hp Q

theorem MvPolynomialAevalCondition_35.valueNeZero_186 {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : MvPolynomialAevalCondition_35 M τ z) {c : CharZeroDerivationRankGermData g M} (hc : ∃ w, expInProof_2 M τ w c ≠ 0) (j : J) :
    expInProof_2 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [expInProof_61] using h fun _ => w) hw
  · simpa [expInProof_61] using h

theorem algebraMapIffAeval {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) :
    P ∈ idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M ↔ ∀ w, aeval (fun c => expInProof_2 M τ w c) P = 0 := by
  rw [mvPolynomialIff_5]
  simp only [eval_map, aeval_def]

end Arithmetic.AbelianHeights.Dual.FilterCondition
