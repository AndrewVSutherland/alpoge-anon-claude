module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
import P.EllipticGaloisImages.QExpansionPrinciple.PeriodPairDistinct
import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm
import P.EllipticGaloisImages.QExpansionPrinciple.QParamSummableNormIff

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma zModMulVec_4 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma zModEqB_4 {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma zModEqB_2 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← zModMulVec_4, mul_inv_cancel, zModEqB_4]

private lemma zModEqB_3 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← zModMulVec_4, inv_mul_cancel, zModEqB_4]

private lemma zModNeZero_11 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← zModEqB_3 g b, h, Matrix.mulVec_zero])

private lemma zModMulVec (withTopInProof_6 : PrimeZModCondition_2) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    periodPair_2 k p a (γ • z) = periodPair_2 k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := withTopInProof_6 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [zModEqB_2] at h

private lemma oneBound_97 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem mdifferentiableConstHasSumIteEqGt (p : ℕ) :
    MDiffHasSumCondition p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem MDiffHasSumCondition.subIdentity_101 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : MDiffHasSumCondition p B f φ) (c : ℂ) :
    MDiffHasSumCondition p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem MDiffHasSumCondition.mulGt_33 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : MDiffHasSumCondition p B f φ) (u : ℂ) :
    MDiffHasSumCondition p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem MDiffHasSumCondition.addGtHasAntidiagonal {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : MDiffHasSumCondition p a f φ) (hg : MDiffHasSumCondition p b g ψ) :
    MDiffHasSumCondition p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hasSumMemAntidiagonal (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def CorollariesCondition_100 (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ MDiffHasSumCondition p B f φ

private lemma oneGt_3 (p : ℕ) (A : Subring ℂ) : CorollariesCondition_100 p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    mdifferentiableConstHasSumIteEqGt p⟩

private lemma CorollariesCondition_100.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : CorollariesCondition_100 p A f) (hg : CorollariesCondition_100 p A g) :
    CorollariesCondition_100 p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), MDiffHasSumCondition.addGtHasAntidiagonal h h'⟩

private lemma CorollariesCondition_100.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : CorollariesCondition_100 p A f) (μ : ℕ) : CorollariesCondition_100 p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using oneGt_3 p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma prodGt_21 {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, CorollariesCondition_100 p A (f i)) :
    CorollariesCondition_100 p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using oneGt_3 p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma subGt_8 (withTopInProof_5 : PrimeZModCondition) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (subringInProof_6 p : Set ℂ) ⊆ A)
    (hM : ((corollariesInProof_2 k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : CorollariesCondition_100 p A fun z => periodPair_2 k p v z - c := by
  obtain ⟨β, hβ, hexpImpl⟩ := withTopInProof_5 k p v hvImpl
  have hM0Impl : (corollariesInProof_2 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((corollariesInProof_2 k p : ℂ))⁻¹ *
    (β n - if n = p then (corollariesInProof_2 k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert MDiffHasSumCondition.mulGt_33 (MDiffHasSumCondition.subIdentity_101 hexpImpl ((corollariesInProof_2 k p : ℂ) * c))
      ((corollariesInProof_2 k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma mDiff_5 (withTopInProof_5 : PrimeZModCondition) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (periodPair_2 k p b) := by
  obtain ⟨β, -, hexpImpl⟩ := withTopInProof_5 k p b hb
  have hM0Impl : (corollariesInProof_2 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (MDiffHasSumCondition.mulGt_33 hexpImpl ((corollariesInProof_2 k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma normLeDist_2 {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have himImpl := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have hz1Impl : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have hd0Impl : 0 ≤ dist z z₀ := dist_nonneg
  have hexpImpl : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg hd0Impl]; exact hz1Impl)
    rw [abs_of_nonneg hd0Impl] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left hexpImpl himImpl.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem distEqOne
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (hBallMembership_2 : PrimeZModCondition_3) (hgateInProof : PrimeMatrixCondition_2)
    (hJImpl : PeriodPairCondition) (hAddLeS : IdealEquivCondition) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (fIdentity : VAddCondition ι w K hK v')
    (fieldRangeInProof_5 : ZModPeriodPairCondition K p c)
    (hm : ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c) τ (upperHalfPlane c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), MDiffHasSumCondition p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • upperHalfPlane c ≠ γ • g • upperHalfPlane c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • upperHalfPlane c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have isAlgebraicInProof_2 : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have langSilvermanConjectureArithmetic : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have hValuationEqHw : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, fIdentity _ h0, e', vAddIdentity hwv, hValuationEqOne_2]
    simp
  have hv2Impl : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at hValuationEqHw
    refine le_antisymm (by simpa using oneBound_97 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := hValuationEqHw.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (oneBound_97 v' _)
  have hExpIdentity_5 : v' ((corollariesInProof_2 (corollariesInProof_7 c) p : ℕ) : K) = 1 := by
    have e : ((corollariesInProof_2 (corollariesInProof_7 c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((corollariesInProof_7 c).val + 1) := by
      rw [corollariesInProof_2]
      push_cast
      ring
    rw [e, map_pow, map_mul, hv2Impl, hValuationEqHw, mul_one, one_pow]
  have hCoeffEqMulPos : ((corollariesInProof_2 (corollariesInProof_7 c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((corollariesInProof_2 (corollariesInProof_7 c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, hExpIdentity_5, inv_one]
    · simp
  have hcyc : (subringInProof_6 p : Set ℂ) ⊆ A := by
    have hPowEqPolynomial_2 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hPowEqPolynomial_2
    have hAdjoinMembership_2 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have hzAImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine isAlgebraicInProof_2 hAdjoinMembership_2 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, hAdjoinMembership_2⟩ : K) ^ p = 1 := by
        ext
        simpa using hPowEqPolynomial_2
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : subringInProof_6 p ≤ A := by
      unfold subringInProof_6
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hzAImpl)
    exact hle
  have hIsIntegralEqIntermediateField : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (subringInProof_6 p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, hSubringGtMvPolynomial, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : subringInProof_6 p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show subringInProof_6 p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show subringInProof_6 p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, hSubringGtMvPolynomial.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ corollariesInProof_17 c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : periodPair_2 (corollariesInProof_7 c) p a (g • upperHalfPlane c) ∈ K)
        (hb : periodPair_2 (corollariesInProof_7 c) p b (g • upperHalfPlane c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 hb0Impl hab ha hb
    have ha' := zModNeZero_11 g⁻¹ ha0
    have hb' := zModNeZero_11 g⁻¹ hb0Impl
    obtain ⟨hNeInProof, m, hint⟩ :=
      periodPairDistinct modularFormInProof_3 ha' hb' hab
    rw [← zModMulVec withTopInProof_6, ← zModMulVec withTopInProof_6] at hNeInProof hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = periodPair_2 (corollariesInProof_7 c) p b (g • upperHalfPlane c) -
        periodPair_2 (corollariesInProof_7 c) p a (g • upperHalfPlane c) := rfl
    have hd0Impl : d ≠ 0 := fun h => hNeInProof (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (periodPair_2 (corollariesInProof_7 c) p b (g • upperHalfPlane c) -
        periodPair_2 (corollariesInProof_7 c) p a (g • upperHalfPlane c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := hIsIntegralEqIntermediateField y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ hd0Impl]
    have hgeImpl : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, hValuationEqHw, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', hInteger_5, -⟩ := hm b hb0Impl
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le hInteger_5 hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle hgeImpl
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ differentiableOnIdentity, differentiableOnIdentity ∈ P ↔
      differentiableOnIdentity.1 ≠ 0 ∧ differentiableOnIdentity.2 ≠ 0 ∧ ∀ U ∈ corollariesInProof_17 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec differentiableOnIdentity.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec differentiableOnIdentity.1) :=
    ⟨Finset.univ.filter fun differentiableOnIdentity => differentiableOnIdentity.1 ≠ 0 ∧ differentiableOnIdentity.2 ≠ 0 ∧ ∀ U ∈ corollariesInProof_17 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec differentiableOnIdentity.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec differentiableOnIdentity.1),
      fun differentiableOnIdentity => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ differentiableOnIdentity ∈ P, (periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.1 z -
      periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have hMDiffIdentity : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (periodPair_2 (corollariesInProof_7 c) p b) :=
    fun b hb => mDiff_5 withTopInProof_5 _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun differentiableOnIdentity _ => ?_
    have h := withTopInProof_6 (corollariesInProof_7 c) p δ differentiableOnIdentity.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have hfunImpl : (fun z => T (γ • z)) = fun z => ∏ differentiableOnIdentity ∈ P,
        (periodPair_2 (corollariesInProof_7 c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec differentiableOnIdentity.1) z -
          periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun differentiableOnIdentity _ => by rw [zModMulVec withTopInProof_6 _ γ]
    obtain ⟨B, φ, hφ, hexpImpl⟩ := prodGt_21 P _ fun differentiableOnIdentity hab => by
      obtain ⟨ha, hb, -⟩ := (hP differentiableOnIdentity).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm differentiableOnIdentity.2 hb
      exact (subGt_8 withTopInProof_5 _ A hcyc hCoeffEqMulPos (zModNeZero_11 γ⁻¹ ha)
        (isAlgebraicInProof_2 h₂ hle)).pow μ₀
    exact ⟨B, φ, hfunImpl ▸ hexpImpl, fun n => langSilvermanConjectureArithmetic (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have hallImpl : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (corollariesInProof_17 c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (oneMembership c), by simp [ha']⟩
        · have ha0 := zModNeZero_11 g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, hUe⟩ := hnot ha0 (zModNeZero_11 _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [zModMulVec_4, zModMulVec_4, hUe, zModEqB_3]
      obtain ⟨U, hU, hUe⟩ := hgateInProof p _ _ 1 (by omega)
        (Finset.card_image_le.trans (cardBound_25 c)) hallImpl
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at hUe
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have hred : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext hUe
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← hred]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (iffReduceIteModularGroup c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ differentiableOnIdentity ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.1 z -
          periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (periodPair_2 (corollariesInProof_7 c) p a z -
        periodPair_2 (corollariesInProof_7 c) p a (γ • g • upperHalfPlane c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, zModMulVec withTopInProof_6 _ γ a]
    have houseCoeff : Continuous R := by
      have : R = fun z => ∏ differentiableOnIdentity ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.1 z -
            periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun differentiableOnIdentity hab => ?_
      have hAlgebraMapNeHv := ((hP differentiableOnIdentity).1 (Finset.mem_of_mem_erase hab)).1
      exact ((hMDiffIdentity _ hAlgebraMapNeHv).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • upperHalfPlane c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := normLeDist_2 (hMDiffIdentity a ha) z₀
    obtain ⟨ε₂, hε₂, aevalInProof_80⟩ := Metric.continuous_iff.1 houseCoeff z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have hd1Impl : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have hd2Impl : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have toExtInProof_20 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := aevalInProof_80 z hd2Impl
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖periodPair_2 (corollariesInProof_7 c) p a z - periodPair_2 (corollariesInProof_7 c) p a z₀‖ ≤ C₁ * r :=
      (hlip z hd1Impl).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖periodPair_2 (corollariesInProof_7 c) p a z - periodPair_2 (corollariesInProof_7 c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) toExtInProof_20 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ differentiableOnIdentity ∈ P, ∃ h : periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.1 τ -
        periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro differentiableOnIdentity hab
      obtain ⟨ha, hb, hab'⟩ := (hP differentiableOnIdentity).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm differentiableOnIdentity.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm differentiableOnIdentity.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep differentiableOnIdentity.1 differentiableOnIdentity.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun differentiableOnIdentity hab => K.pow_mem (hfac differentiableOnIdentity hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ differentiableOnIdentity ∈ P.attach, (⟨_, (hfac differentiableOnIdentity.1 differentiableOnIdentity.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun differentiableOnIdentity => (periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.1 τ -
        periodPair_2 (corollariesInProof_7 c) p differentiableOnIdentity.2 (g • upperHalfPlane c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun differentiableOnIdentity _ => by rw [map_pow, (hfac differentiableOnIdentity.1 differentiableOnIdentity.2).2, one_pow]

end Corollaries
