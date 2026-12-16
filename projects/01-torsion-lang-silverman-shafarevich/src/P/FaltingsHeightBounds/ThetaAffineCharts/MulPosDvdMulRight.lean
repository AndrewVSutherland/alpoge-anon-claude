module
public import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter InterSubsetInterComplInterTheory

private lemma rMembership_11 {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, hIdealDivisibility, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, hrtImpl⟩ := h 𝔪 hIdealDivisibility
  exact ht (hle hrtImpl)

private lemma aEqB_132 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma analyticOnNhdUniv_2
    (hθ : ∀ c : CharZeroDerivationRankGermData g M, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) : AnalyticOnNhd ℂ (integralClosureLocalRing i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : integralClosureLocalRing i τ (MvPolynomial.C a : MvPolynomial (CharZeroDerivationRankGermData g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvPolynomialEval_3]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : integralClosureLocalRing i τ (p + q) = fun z => integralClosureLocalRing i τ p z + integralClosureLocalRing i τ q z :=
      funext fun z => addIdentity_320 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : integralClosureLocalRing i τ (p * MvPolynomial.X c) =
        fun z => integralClosureLocalRing i τ p z * expInProof_2 M τ z c := by
      funext z
      rw [mulIdentity_496]
      simp [integralClosureLocalRing, mvPolynomialEval_3]
    rw [this]
    exact hp.mul (hθ c)

private lemma equivReflEqEval_3 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a : intermediateFieldInProof_4 hM ρ) (p : Polynomial L) :
    ∀ᶠ z in filterInProof_15 g,
      equivRefl_2 i τ (Polynomial.aeval a p) z = (p.map i).eval (equivRefl_2 i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, equivReflIdentity_3 hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [equivReflIdentity hS (algebraMap L _ c) (a ^ n),
      equivReflIdentity_2 (hM := hM) hS c, equivReflIdentity_5 hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma equivReflEqW (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    (hθ : ∀ c : CharZeroDerivationRankGermData g M, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ)
    (reflInProof_12 : AnalyticOnNhdUnivCondition) {k : intermediateFieldInProof_4 hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, equivRefl_2 i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := evalDistinct_4 k
  have oneLeExpExp : ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [equivReflEqEval_3 hS k p, equivReflIdentity_2 (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => integralClosureLocalRing i τ P z - w * integralClosureLocalRing i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (analyticOnNhdUniv_2 hθ P).sub (analyticOnNhd_const.mul (analyticOnNhdUniv_2 hθ Q))
  have hdivImpl := equivReflDistinct hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, measureMonoNull ?_⟩
    filter_upwards [hdivImpl] with z hz
    have e : equivRefl_2 i τ k z = integralClosureLocalRing i τ P z / integralClosureLocalRing i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact reflInProof_12 g (f w) (hf w) (hex w hw)
    have hallImpl := (eventually_all_finset _).2 hae
    obtain ⟨z, hz1Impl, hz2, hz3⟩ :=
      (hallImpl.and ((measureMonoNull oneLeExpExp).and (measureMonoNull hdivImpl))).exists
    refine absurd ?_ (hz1Impl _ hz2)
    have e : equivRefl_2 i τ k z = integralClosureLocalRing i τ P z / integralClosureLocalRing i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma finiteTypeIntegralClosure (b : CharZeroDerivationRankGermData g M) :
    Algebra.FiniteType (integralClosure L (coordBlowupChartRing hM ρ b)) (coordBlowupChartRing hM ρ b) := by
  classical
  let gen : CharZeroDerivationRankGermData g M → coordBlowupChartRing hM ρ b := fun c =>
    ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : intermediateFieldInProof_4 hM ρ) (hx : x ∈ coordBlowupChartRing hM ρ b),
      (⟨x, hx⟩ : coordBlowupChartRing hM ρ b) ∈
        Algebra.adjoin (integralClosure L (coordBlowupChartRing hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (coordBlowupChartRing hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (coordBlowupChartRing hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (coordBlowupChartRing hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (coordBlowupChartRing hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma algebraMapIff_23 {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (hIdealDivisibility : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have hInjectiveIdentity_4 : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have hInjectiveEqBy_49 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply hIdealDivisibility.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 hInjectiveEqBy_49
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 hInjectiveIdentity_4
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma algebraMapIff_45 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    (hθ : ∀ c : CharZeroDerivationRankGermData g M, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ)
    (reflInProof_12 : AnalyticOnNhdUnivCondition) (b : CharZeroDerivationRankGermData g M) (𝔪 : Ideal (coordBlowupChartRing hM ρ b))
    (hIdealDivisibility : 𝔪.IsMaximal) :
    ∃ φ : coordBlowupChartRing hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) ∧
      (∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
        ∀ᵐ z, equivRefl_2 i τ (k : intermediateFieldInProof_4 hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have hCalg : ∀ c : integralClosure L (coordBlowupChartRing hM ρ b),
      IsAlgebraic L ((c : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) := fun c =>
    (IsIntegral.map (coordBlowupChartRing hM ρ b).val c.2).isAlgebraic
  have hmemC : ∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (coordBlowupChartRing hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (coordBlowupChartRing hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (hCalg c)
    let d₀ : coordBlowupChartRing hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, hmemC d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (coordBlowupChartRing hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, equivRefl_2 i τ ((c : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) z = w :=
    fun c => equivReflEqW hS hθ reflInProof_12 (hCalg c)
  choose σf hMem_33 using hconst
  have hMatrixZModEqAdd : ∀ a : L, σf (algebraMap L (integralClosure L (coordBlowupChartRing hM ρ b)) a) = i a :=
    fun a => aEqB_132 (hMem_33 _) (measureMonoNull (equivReflIdentity_2 (hM := hM) hS a))
  let σ : integralClosure L (coordBlowupChartRing hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using hMatrixZModEqAdd 1
      map_mul' := fun x y => aEqB_132 (hMem_33 (x * y)) (by
        filter_upwards [hMem_33 x, hMem_33 y, measureMonoNull (equivReflIdentity hS
          ((x : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ)
          ((y : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using hMatrixZModEqAdd 0
      map_add' := fun x y => aEqB_132 (hMem_33 (x + y)) (by
        filter_upwards [hMem_33 x, hMem_33 y, measureMonoNull (equivReflIdentity_3 hS
          ((x : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ)
          ((y : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (coordBlowupChartRing hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (coordBlowupChartRing hM ρ b)) (coordBlowupChartRing hM ρ b) :=
    finiteTypeIntegralClosure b
  obtain ⟨φ, hPolynomialEqEval, hkerImpl⟩ := algebraMapIff_23 hinv σ 𝔪 hIdealDivisibility
  refine ⟨φ, fun a => ?_, fun k hk => ?_, hkerImpl⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (coordBlowupChartRing hM ρ b))
      (coordBlowupChartRing hM ρ b) a]
    exact (hPolynomialEqEval _).trans (hMatrixZModEqAdd a)
  · filter_upwards [hMem_33 ⟨k, hmemC k hk⟩] with z hz
    exact hz.trans (hPolynomialEqEval ⟨k, hmemC k hk⟩).symm

theorem mulPosDvdMulRight_2 : ArithmeticAbelianHeightsCondition_80 := by
  intro hAn reflInProof_12 existsMemOfMeasureNeZeroOfAe reflInProof_15 hLoc g
  obtain ⟨M₁, hM₁, hP⟩ := reflInProof_15 g
  obtain ⟨M₂, hM₂, hL⟩ := hLoc g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, integralClosureInProof_4⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : CharZeroDerivationRankGermData g M, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : UltrafilterTendstoTendstoCharZero i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, existsMemOfMeasureNeZeroOfAe g M τ hτ L i⟩
  refine rMembership_11 (coordBlowupChartRing hM ρ b) (r : intermediateFieldInProof_4 hM ρ) fun 𝔪 hIdealDivisibility => ?_
  obtain ⟨φ, algebraMapCoordBlowupChartRing, hIntegralClosure_5, hkerImpl⟩ := algebraMapIff_45 hS hθ reflInProof_12 b 𝔪 hIdealDivisibility
  obtain ⟨z₀, hz₀, hCoeffIdentity_47⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ algebraMapCoordBlowupChartRing hIntegralClosure_5
  have hU : IsOpen {z : Fin g → ℂ | expInProof_2 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, hrtImpl⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ algebraMapCoordBlowupChartRing hIntegralClosure_5 hz₀ hCoeffIdentity_47 r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae integralClosureInProof_4⟩
  refine ⟨t, fun ht => hφt ((hkerImpl t).2 ht), ?_⟩
  rw [hrtImpl]
  exact s.2

end Arithmetic.AbelianHeights
