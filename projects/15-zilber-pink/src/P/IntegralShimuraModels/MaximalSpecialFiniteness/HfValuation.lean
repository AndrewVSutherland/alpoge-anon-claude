import Mathlib
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid Bd subfieldInProof_2 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic OverValuationCondition_2 SubmoduleSubmoduleValuationCondition SubMembershipCoprimeRedUData)

theorem valuationEqOne_168 (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have hdle : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra hNeInProof
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne hdle hNeInProof
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem xMemV_6 (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have hvImpl : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := hvImpl.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem aMemV_4 (a : ℂ) (ha : a ∈ AlgebraicNumbersImpl) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := xMemV_6 V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := valuationEqOne_168 V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have hvalImpl : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (hvalImpl ▸ (V.valuation_le_one_iff _).2 hmem)

theorem hNMulPosGt_2 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : PrimeValuationSubringCondition P) (hQ : PrimeValuationSubringCondition Q) :
    PrimeValuationSubringCondition fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem prodPosDvdProdOfMemGt {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, PrimeValuationSubringCondition (P i)) : PrimeValuationSubringCondition fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem hfInProof_8 {K K' : dualNumber} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : InjInjectivePadicValNatData K' V p) : InjInjectivePadicValNatData K V p := fun a ha hvImpl => h a (hle ha) hvImpl

theorem finiteDimensionalIntermediateFieldGt {ι : Type} [Fintype ι] {P : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, FiniteDimensionalValuationSubring (P i)) :
    FiniteDimensionalValuationSubring fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := prodPosDvdProdOfMemGt (P := fun i p V => ∀ h, InjInjectivePadicValNatData (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl splitsMinpoly i => hh p hp hpd V hV i hl (hfInProof_8 (le_iSup K i) V p splitsMinpoly)⟩

theorem hfGt {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : FiniteDimensionalValuationSubring P) (hQ : FiniteDimensionalValuationSubring Q) :
    FiniteDimensionalValuationSubring fun p v => P p v ∧ Q p v := by
  have := finiteDimensionalIntermediateFieldGt (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem hfInProof_6 {P : ∀ p, valuationSubringInProof p → Prop} (h : expAevalIdentity P) : FiniteDimensionalValuationSubring P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem hfGt_2 {Q : ℕ → ValuationSubring ℂ → Prop} (h : PrimeValuationSubringCondition Q) : expAevalIdentity fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem valuationLtOne_83 {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have hidImpl : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hidImpl]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem algebraicNumbersEqSingle {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ AlgebraicNumbersImpl)
    (hspImpl : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ AlgebraicNumbersImpl) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : AlgebraicNumbersImpl →+* ℂ := algebraMap AlgebraicNumbersImpl ℂ
  let up : (Fin n → AlgebraicNumbersImpl) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → AlgebraicNumbersImpl) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → AlgebraicNumbersImpl) ∈ Submodule.span AlgebraicNumbersImpl W' := by
    by_contra hx
    obtain ⟨f, hf, hmapImpl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → AlgebraicNumbersImpl, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → AlgebraicNumbersImpl := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have hMemOfIsOpenOfClosureSingletonEq : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span AlgebraicNumbersImpl W').map f := Submodule.mem_map_of_mem (Submodule.subset_span hMemOfIsOpenOfClosureSingletonEq)
        rw [hmapImpl] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have hkerImpl : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [hspImpl] at hkerImpl
    have h0 : F (up (Pi.single b 1)) = 0 := hkerImpl Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → AlgebraicNumbersImpl => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem degreeIdentity_13 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.optionEquivLeftEqZero c) = s.1 ^ c.degree * T.ev x (m.optionEquivLeftEqZero c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.z1Impl i s x
  simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem valuationEqOne_121 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.Pt V x) (h2 : m.Pt V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.Pt V y → m.Pt V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy intermediateFieldAdjoin_54
    obtain ⟨c, hc, hcvImpl⟩ := hy.2
    have hint : T.ev (t • y) (m.optionEquivLeftEqZero c) ∈ V := by
      simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (intermediateFieldAdjoin_54.1 i) _
    have hdegImpl : 0 < c.degree := by rw [m.hDegreeEqE.2 c hc]; exact m.hDegreeEqE.1
    rw [degreeIdentity_13] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, hcvImpl, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) hdegImpl.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem unitsValMul_2 {T : subgroupInProof} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : AevalNormCondition V Δ x f) : AevalNormCondition V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.mvPolynomialNeAeval, smul_smul]

theorem invSmulSmul_2 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : MvPolynomialIsHomogeneousCondition_2 m V Δ x) : MvPolynomialIsHomogeneousCondition_2 m V Δ (s • x) := by
  intro a ha
  apply h a
  have := unitsValMul_2 V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem matrixInProof_806 {T : subgroupInProof} {a b : ℕ} {f g : T.R} (hf : T.matrixInProof_16 a f) (hg : T.matrixInProof_16 b g) :
    T.matrixInProof_16 (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem matrixInProof_776 {T : subgroupInProof} {a : ℕ} {f : T.R} (hf : T.matrixInProof_16 a f) (k : ℕ) : T.matrixInProof_16 (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem matrixInProof_697 {T : subgroupInProof} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.matrixInProof_16 j g) (hg0 : g ≠ 0) (hP : T.matrixInProof_16 N P) (he : f * g = P) : T.matrixInProof_16 (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.grImpl f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi hNeInProof
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have oneLeExpExp : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          matrixInProof_806 (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact oneLeExpExp (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, hNeInProof.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases hAddLeN : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi hNeInProof; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 hAddLeN.2) h
    rw [hf']; exact hu (N - j) s x
  · have rEqZero : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply hAddLeN; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [rEqZero]; simp

theorem matrixInProof_758 {T : subgroupInProof} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.AlgebraicNumbersMatrixIntermediate) (I : toLexInProof m) :
    T.matrixInProof_16 (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.rangeIff _).2 ⟨1, _, _, m.z1Impl _, m.z1Impl _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.rangeIff (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have hvImpl : T.integralIdentity t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [subgroupInProof.integralIdentity, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, hvImpl, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have hJImpl : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [hJImpl]; intro s x; show T.ev (s • x) 0 = _; simp
  · have hNeInProof : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, hvImpl]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ hNeInProof
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have hdegImpl : T.matrixInProof_16 (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      matrixInProof_806 (matrixInProof_806 (matrixInProof_776 (m.z1Impl _) _) T.hNeInProof_2.2) hf'
    have := matrixInProof_697 hG hg' hg0 hdegImpl hP
    have he2Impl : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [he2Impl] at this

theorem matrixDegree_3 {T : subgroupInProof} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.AlgebraicNumbersMatrixIntermediate)
    (c : m.κ →₀ ℕ) (I : toLexInProof m) : T.matrixInProof_16 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (prodMemF m c I) :=
  matrixInProof_806 (fun s x => degreeIdentity_13 m s x c) (matrixInProof_806 (m.z1Impl _) (matrixInProof_758 hG m I))

theorem valueNeZero_275 {T : subgroupInProof} {d : ℕ} {h : T.R} (hd : T.matrixInProof_16 d h) (s : ℂˣ) (y : T.X)
    (hNeInProof : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => hNeInProof (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem hfInProof_9 {P Q : ℕ → ValuationSubring ℂ → Prop} (h : PrimeValuationSubringCondition P) (hPQ : ∀ p V, P p V → Q p V) :
    PrimeValuationSubringCondition Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem hfInProof_5 {P Q : ∀ p, valuationSubringInProof p → Prop} (h : FiniteDimensionalValuationSubring P) (hPQ : ∀ p v, P p v → Q p v) : FiniteDimensionalValuationSubring Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev hfInProof_3 {D : Dt} (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) := {U : CoeffConstantZeroCondition D.n // ValuationPrimesFinrankCondition c 𝔱 U}

theorem hfInProof_2 : FullConditionMatrixCondition_3 := by
  intro hfInProof_10 secInProof_7 hfInProof_13 secInProof_4 secInProof_9 leAddOfNonnegLeft injectiveAlgebraMap_25 secInProof_5 secInProof_8 matInProof_12 hfInProof_14
  intro S hS D c 𝔱 M T o m containsSpecialLinearLog hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (secInProof_7 T).1
  obtain ⟨hValueNonneg_31, pullInProof_23, -⟩ := injectiveAlgebraMap_25 D c 𝔱 containsSpecialLinearLog
  have hB := leAddOfNonnegLeft D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, hContinuousIdentity_3, hHf_16⟩ := hB.1 c hValueNonneg_31
  have hcXImpl : c ∈ D.X := hValueNonneg_31.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c hcXImpl).1.trans hContinuousIdentity_3.symm)
  haveI : Finite (hfInProof_3 c 𝔱) := pullInProof_23.to_subtype
  haveI : Fintype (hfInProof_3 c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := hfInProof_14 S hS D c 𝔱 M T o m containsSpecialLinearLog hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN subringInProof_9 hVr hl splitsMinpoly => ?_⟩
  have hLr := hL' r hr hrN subringInProof_9 hVr hl splitsMinpoly
  choose W hFiniteDimensionalIdentity hIsIntegralIdentity_19 hWEqPolynomial toLexInProof_11 using
    fun (q : hfInProof_3 c 𝔱 × toLexInProof m) => hLr q.1.1 q.1.2 x₀ hContinuousIdentity_3 hHf_16 q.2
  have hAI : ∀ q : toLexInProof m × Fin (T.n + 1), PrimeValuationSubringCondition fun _ V =>
      Submodule.span ℂ (⋃ u : hfInProof_3 c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : hfInProof_3 c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases hspImpl : Submodule.span ℂ (⋃ u : hfInProof_3 c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := algebraicNumbersEqSingle _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact hIsIntegralIdentity_19 _ ξ hu) hspImpl q.2
      have := prodPosDvdProdOfMemGt (P := fun i _ V => a i ∈ V) fun i => aMemV_4 (a i) (ha i)
      exact hfInProof_9 this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h hspImpl⟩
  have A1 := finiteDimensionalIntermediateFieldGt toLexInProof_11
  have A2 := hfInProof_6 hB.2
  have BallEncardCondition := hfInProof_6 (matInProof_12 D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, hOneBound_54, frameInProof_4⟩ := hS D D
  have BallSigCondition : FiniteDimensionalValuationSubring fun p v => ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y → MvPolynomialIsHomogeneousCondition_4 v (S.C D) (algebraicIndependentEqZero α y) :=
    hfInProof_6 ⟨N₄, hOneBound_54, fun p hp hpd V hV h => (frameInProof_4 p hp hpd ⟨V, h⟩).2.1⟩
  have BallDifferentiableOnCondition := hfInProof_6 (hfGt_2 ((hfInProof_10 T m m).2 x₀ hHf_16))
  have CardBallCondition := hfInProof_6 (hfGt_2 (prodPosDvdProdOfMemGt hAI))
  have hcardpos : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have LieVanishingIdealCondition : FiniteDimensionalValuationSubring fun p (_ : valuationSubringInProof p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    hfInProof_6 (hfGt_2 (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos hcardpos, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold MatrixSubmoduleCondition
  refine hfInProof_5 (hfGt A1 (hfGt A2 (hfGt BallEncardCondition (hfGt BallSigCondition
    (hfGt BallDifferentiableOnCondition (hfGt CardBallCondition LieVanishingIdealCondition)))))) ?_
  rintro p v ⟨h1, h2, h3Impl, h4, h5, h6Impl, hpr, hcard⟩ Δ x hΔ hxc h3InProof
  have differentiableAtInProof_33 := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (hContinuousIdentity_3.trans hxc.symm)
  have hsuImpl : v.V.valuation s.1 = 1 := valuationEqOne_121 m v.V x₀ s h5 (hs ▸ h3InProof)
  rw [hs]
  refine invSmulSmul_2 m v.V Δ x₀ s hsuImpl ?_
  obtain ⟨I, τ, hSec_7⟩ := (secInProof_4 T m v.V p differentiableAtInProof_33 x₀).1 h5
  have hKpImpl : intermediateFieldAlgebraicClosure m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr differentiableAtInProof_33.1).2 (Ne.symm hpr))
    have hallImpl : r ^ j ∈ ActValidCondition D.n p := ⟨pow_pos hr.pos j, fun l hl hLdNonneg => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow hLdNonneg)
      subst this; exact hcard⟩
    exact h3Impl h4 (r ^ j) hcop (Or.inl hallImpl) η hj η (Subgroup.mem_zpowers η)
  apply secInProof_9 T m v.V p differentiableAtInProof_33 Δ x₀ I τ hKpImpl hSec_7
  intro j f hfB hfDImpl hfI hfVImpl b
  obtain ⟨c', hc', framesInProof_11⟩ := hSec_7.2.1
  have hne0 : T.ev x₀ (prodMemF m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at framesInProof_11; exact zero_ne_one framesInProof_11
  have hNeInProof : T.ev (o.sec c) (prodMemF m c' I) ≠ 0 :=
    valueNeZero_275 (matrixDegree_3 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact hne0)
  have hspImpl := secInProof_8 D (S.C D) M T o m hM h3 hIs c 𝔱 containsSpecialLinearLog c' hc' I hNeInProof
  have hspImpl_2 : Submodule.span ℂ (⋃ u : hfInProof_3 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← hspImpl, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : hfInProof_3 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (hWEqPolynomial (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := h6Impl (I, b) hspImpl_2
  refine valuationLtOne_83 v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨wittVectorSubfield_16, Δ', -, hValueNeZero_15⟩ := (secInProof_5 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have hvan : AevalNormCondition v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have existsCongr : η ∈ Δ := (hΔ η).2 ((hValueNeZero_15 η).1 hη).1
    have := hfVImpl η existsCongr t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨g0Impl, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j hValueNeZero_15 f hfB f hfB hfDImpl hfDImpl
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) hvan
  have hSec_2 : g0Impl = f := by simpa using hg0
  subst hSec_2
  exact hW τ hSec_7 (g i) hu

end PureShimura.HeckeFrobenius
