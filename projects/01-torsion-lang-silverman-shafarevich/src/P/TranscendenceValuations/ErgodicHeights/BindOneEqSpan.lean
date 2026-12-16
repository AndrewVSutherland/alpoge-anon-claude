import P.TranscendenceValuations.ConstructibleSets.BorelSpaceCondition
import P.TranscendenceValuations.ErgodicHeights.NeBotIsPrime
import P.TranscendenceValuations.ErgodicHeights.BallEncard
import P.TranscendenceValuations.ErgodicHeights.Slice

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.OneEqSpanAeCondMemTheory
open MvPolynomial MeasureTheory Filter Topology ErgodicHeights.A ValuationHeightToolkit
open scoped ENNReal BoundedContinuousFunction

theorem fractionRingAlgebraMap (r : ℕ) : ∃ (ν : Measure (Fin r → ℂ)) (c : ℝ), mvPowerSeries ν c := by
  let S : Set (Fin r → ℂ) := Set.univ.pi fun _ => {t | 1 < ‖t‖ ∧ ‖t‖ < 2}
  have o : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have b : volume S ≠ ⊤ := ((measure_mono fun t h => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
    fun i => (h i trivial).2.le)).trans_lt (measure_closedBall_lt_top (x := 0) (r := 2))).ne
  have n : volume S ≠ 0 := (o.measure_pos _ ⟨fun _ => 3 / 2, fun _ _ => by norm_num⟩).ne'
  have pr := ProbabilityTheory.cond_isProbabilityMeasure_of_finite n b
  refine ⟨ProbabilityTheory.cond volume S, r, pr, ProbabilityTheory.cond_absolutelyContinuous, fun θ h => ?_, ?_, Nat.cast_nonneg _⟩
  · have m : MeasurePreserving (θ * ·) volume volume := volume_preserving_pi fun i =>
      (rotation ⟨θ i, mem_sphere_zero_iff_norm.2 (h i)⟩).measurePreserving
    have e : (θ * ·) ⁻¹' S = S := by ext t; simp [S, h]
    have := (m.restrict_preimage o.measurableSet).map_eq
    rw [e] at this
    rw [ProbabilityTheory.cond, Measure.map_smul, this]
    exact m.measurable.aemeasurable
  · refine (lintegral_mono_ae (g := fun _ => .ofReal r) ?_).trans (by simp)
    filter_upwards [ProbabilityTheory.ae_cond_mem o.measurableSet] with t ht
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    have := ht i trivial
    rw [abs_of_nonneg (Real.log_nonneg this.1.le)]
    exact (Real.log_le_sub_one_of_pos (by linarith [this.1])).trans (by linarith [this.2])

variable {ι : Type}
theorem mvPolynomialIdentity_13 {P : valuationSubringInProof ι} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  have := AddOneInjQuotientBotTheory.hom h c x
  rwa [mul_comm, show (fun i => x i * c) = c • x from funext fun i => mul_comm _ _] at this
theorem small {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} (h : ∀ l, (d : ℝ) ^ l * a ≤ c) : a ≤ 0 := le_of_not_gt fun a0 => by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c / a) (show (1 : ℝ) < d by exact_mod_cast hd)
  exact (h l).not_gt ((div_lt_iff₀ a0).1 hl)

section cn
variable {d : ℕ} (A : NumberFieldFinrankCondition_4) (C : addSubgroupLam d) {x : C.κ → ℂ}
theorem powNeZero_33 (m : x ∈ idealMvPolynomial_9 C.J) (n : x ≠ 0) (l : ℕ) : (ev C.F)^[l] x ∈ idealMvPolynomial_9 C.J ∧ (ev C.F)^[l] x ≠ 0 := by
  induction l with
  | zero => exact ⟨m, n⟩
  | succ l h => rw [Function.iterate_succ_apply']; exact ⟨C.maps h.1, fun z => h.2 (C.nz _ h.1 z)⟩
theorem powIdentity_317 (c : ℂ) (l : ℕ) : (ev C.F)^[l] (c • x) = c ^ d ^ l • (ev C.F)^[l] x := by
  induction l with
  | zero => simp
  | succ l h =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, pow_succ d, pow_mul]
    exact funext fun k => mvPolynomialIdentity_13 (C.hom k) (c ^ d ^ l) ((ev C.F)^[l] x)
theorem unfoldPowIdentityEq_3 (h0 : IntegrableLogCondition) (m : x ∈ idealMvPolynomial_9 C.J) (n : x ≠ 0) {c : ℂ} (c0 : c ≠ 0) : prodMemF A C (c • x) = prodMemF A C x := by
  unfold prodMemF
  congr 1
  funext l
  rw [powIdentity_317, (h0 A.toMeasureIsProbabilityMeasureData _ Unit _ (powNeZero_33 C m n l).2).2.2.1 _ (pow_ne_zero _ c0)]
theorem valueNonneg_321 (h0 : IntegrableLogCondition) (h : submoduleInProof_44) (hd : 2 ≤ d) (m : x ∈ idealMvPolynomial_9 C.J) (n : x ≠ 0) : 0 ≤ prodMemF A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  refine neg_nonpos.1 (small hd (c := c) fun l => ?_)
  linarith [(abs_le.1 ((hc x m n).1 l)).2, (h0 A.toMeasureIsProbabilityMeasureData _ Unit _ (powNeZero_33 C m n l).2).2.1]
theorem powIdentity_783 (h : submoduleInProof_44) (hd : 2 ≤ d) (m : x ∈ idealMvPolynomial_9 C.J) (n : x ≠ 0) (k : ℕ) : prodMemF A C ((ev C.F)^[k] x) = d ^ k * prodMemF A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  have e : ∀ l, |(d : ℝ) ^ l * (prodMemF A C ((ev C.F)^[k] x) - d ^ k * prodMemF A C x)| ≤ 2 * c := fun l => by
    have h1 := abs_le.1 ((hc x m n).1 (l + k))
    have h2 := abs_le.1 ((hc _ (powNeZero_33 C m n k).1 (powNeZero_33 C m n k).2).1 l)
    rw [Function.iterate_add_apply, pow_add] at h1
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (small hd (c := 2 * c) fun l => ?_))
  simpa [abs_mul] using e l
abbrev intermediateFieldBound (p : Ideal (valuationSubringInProof C.κ)) := smImpl A p (fun _ : Unit => C) fun _ => X
theorem depEqCoeff : ev (X : ι → valuationSubringInProof ι) = id := by ext x k; simp [ev]
theorem genIdentity_28 (p : Ideal (valuationSubringInProof C.κ)) : intermediateFieldBound A C p = gen p ⊓ Filter.comap (prodMemF A C) (𝓝 0) := by simp [intermediateFieldBound, smImpl, depEqCoeff]
theorem neBotIffGen (p : Ideal (valuationSubringInProof C.κ)) : (intermediateFieldBound A C p).NeBot ↔ ∀ ε > 0, ∃ᶠ x in gen p, |prodMemF A C x| < ε := by
  rw [genIdentity_28, inf_comm, (Metric.nhds_basis_ball.comap _).inf_neBot_iff]
  simp only [frequently_iff]
  exact forall₂_congr fun ε _ => forall₂_congr fun s _ => exists_congr fun x => by simp [and_comm]
end cn

theorem evalNeZero_2 {p : Ideal (valuationSubringInProof ι)} {g : valuationSubringInProof ι} (h : g ∉ p) : ∀ᶠ x in gen p, x ∈ idealMvPolynomial_9 p ∧ eval x g ≠ 0 :=
  mem_iInf_of_mem g (mem_iInf_of_mem h (mem_principal_self _))
def bindAlgHom (F : ι → valuationSubringInProof ι) (n : ℕ) (k : ι) : valuationSubringInProof ι := (bind₁ F)^[n] (X k)
theorem bindIdentity_11 (F : ι → valuationSubringInProof ι) (n : ℕ) (P : valuationSubringInProof ι) : bind₁ (bindAlgHom F n) P = (bind₁ F)^[n] P := by
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun (algHom_ext fun k => by rw [bind₁_X_right, AlgHom.coe_pow]; rfl) P
theorem idealEqComap_3 (F : ι → valuationSubringInProof ι) (n : ℕ) (p : Ideal (valuationSubringInProof ι)) : (Ideal.comap (bind₁ F))^[n] p = p.comap (bind₁ (bindAlgHom F n)) := by
  ext P
  rw [Ideal.mem_comap, bindIdentity_11]
  induction n generalizing P with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', Ideal.mem_comap, h, Function.iterate_succ_apply]
theorem evalIdentity_8 {κ : Type} (a : κ → valuationSubringInProof ι) (x : ι → ℂ) (P : valuationSubringInProof κ) : eval x (bind₁ a P) = eval (ev a x) P := aeval_bind₁ x a P
theorem evalIdentity_172 (F : ι → valuationSubringInProof ι) (n : ℕ) (x : ι → ℂ) : ev (bindAlgHom F n) x = (ev F)^[n] x := by
  induction n generalizing x with
  | zero => exact congrFun depEqCoeff x
  | succ n h =>
    rw [Function.iterate_succ_apply, ← h]
    funext k
    rw [ev, bindAlgHom, Function.iterate_succ_apply', evalIdentity_8]; rfl
theorem isHomogeneousInProof_76 {F : ι → valuationSubringInProof ι} {d : ℕ} (h : ∀ k, (F k).IsHomogeneous d) (n : ℕ) (k : ι) : (bindAlgHom F n k).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X _ _
  | succ n ih => rw [bindAlgHom, Function.iterate_succ_apply', pow_succ']; exact ih.aeval F h
theorem comapBind {κ : Type} {a : κ → valuationSubringInProof ι} {e : ℕ} (e0 : 0 < e) (h : ∀ k, (a k).IsHomogeneous e) {p : Ideal (valuationSubringInProof ι)} (hp : Hom p) :
    Hom (p.comap (bind₁ a)) := fun P m j => by
  have := hp _ m (e * j)
  have H : ∀ i, bind₁ a (homogeneousComponent i P) ∈ homogeneousSubmodule ι ℂ (e * i) := fun i => (homogeneousComponent_isHomogeneous i P).aeval a h
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_eq_single j] at this
  · rwa [homogeneousComponent_of_mem (H j), ite_eq_left rfl] at this
  · intro i _ n
    rw [homogeneousComponent_of_mem (H i), ite_eq_right fun z => n (Nat.eq_of_mul_eq_mul_left e0 z).symm]
  · intro n
    rw [homogeneousComponent_eq_zero j P (by simpa using n), map_zero, map_zero]

abbrev idealInProof (p : Ideal (valuationSubringInProof ι)) (o : ι) : Ideal (valuationSubringInProof ι) := p ⊔ .span {X o - 1}
theorem subMemIdeal (p : Ideal (valuationSubringInProof ι)) (o : ι) : X o - 1 ∈ idealInProof p o := Ideal.mem_sup_right (Ideal.subset_span rfl)
theorem hmgImpl (o : ι) (P : valuationSubringInProof ι) : ∃ (D : ℕ) (H : valuationSubringInProof ι), H.IsHomogeneous D ∧ ∀ q : Ideal (valuationSubringInProof ι), X o - 1 ∈ q → (H ∈ q ↔ P ∈ q) := by
  obtain ⟨D, H, h, e⟩ := AddOneInjQuotientBotTheory.evalDistinct_2 o P
  refine ⟨D, H, h, fun q m => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e _ _ ((Ideal.Quotient.eq.2 m).trans (map_one _))]
theorem qEqIdeal {p q : Ideal (valuationSubringInProof ι)} {o : ι} (hp : Hom p) (m : X o - 1 ∈ q) (h : ∀ e (P : valuationSubringInProof ι), P.IsHomogeneous e → (P ∈ q ↔ P ∈ p)) :
    q = idealInProof p o := by
  refine le_antisymm (fun P n => ?_) (sup_le (fun P n => ?_) ((Ideal.span_singleton_le_iff_mem _).2 m))
  · obtain ⟨D, H, hH, e⟩ := hmgImpl o P
    exact (e _ (subMemIdeal p o)).1 (Ideal.mem_sup_left ((h _ _ hH).1 ((e q m).2 n)))
  · rw [← sum_homogeneousComponent P]
    exact sum_mem fun j _ => (h _ _ (homogeneousComponent_isHomogeneous j P)).2 (hp P n j)
theorem iffRingHomMemKer {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ι → Ω} {c : Ω} (n : c ≠ 0) {e : ℕ} {P : valuationSubringInProof ι} (h : P.IsHomogeneous e) :
    P ∈ colLeSpan ℂ (fun k => y k / c) ↔ P ∈ colLeSpan ℂ y := by
  simp only [colLeSpan, RingHom.mem_ker, div_eq_mul_inv]
  rw [AddOneInjQuotientBotTheory.hom h, mul_eq_zero, or_iff_left (pow_ne_zero _ (inv_ne_zero n))]
theorem specIdentity {p : Ideal (valuationSubringInProof ι)} (h : p.IsPrime) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), colLeSpan ℂ y = p := by
  let f := (IsScalarTower.toAlgHom ℂ (valuationSubringInProof ι ⧸ p) (FractionRing (valuationSubringInProof ι ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun P => ?_⟩
  rw [colLeSpan, RingHom.mem_ker, ← aeval_unique f]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (valuationSubringInProof ι ⧸ p) (FractionRing (valuationSubringInProof ι ⧸ p)))).trans Ideal.Quotient.eq_zero_iff_mem
theorem idealIdentity_101 (τ : IsUnitCondition) (p : Ideal (valuationSubringInProof ι)) (o : ι) : idealMvPolynomial_9 (idealValuationSubring_3 τ (idealInProof p o)) = {x ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p) | x o = 1} := by
  ext x
  simp [idealMvPolynomial_9, idealValuationSubring_3, Ideal.map_sup, Ideal.map_span, colLeSpan, sub_eq_zero]
theorem containsSpecialLinearGt_2 {d : ℕ} (C : addSubgroupLam d) {q : Ideal (valuationSubringInProof C.κ)} (h : q.IsPrime) {o : C.κ} (m : X o - 1 ∈ q) :
    ContainsSpecialLinearImpl q (evalEqSum (fun _ : Unit => C) (fun _ => X) 0) := by
  refine ⟨0, 1, 1, one_ne_zero, ?_, ⟨{1}, by simp [Submodule.one_eq_span]⟩, ?_⟩
  · rw [Submodule.one_eq_span, Ne, Submodule.span_singleton_eq_bot]; exact one_ne_zero
  rw [← Submodule.one_eq_span, one_mul, mul_one, mul_one, zero_add, pow_one]
  refine Submodule.span_mono ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨fun _ => o, by simpa [evalEqSum, existsDifferentiableOnMetric] using Ideal.Quotient.eq.2 m⟩
  · exact ⟨fun _ => k, by simp [evalEqSum, existsDifferentiableOnMetric]⟩
theorem squeezeZeroDivLeDivOfNonnegRight {S T : Set ℕ} (l : S ⊆ T) (h : A.TendstoIioCondition T) : A.TendstoIioCondition S := squeeze_zero (fun _ => by positivity) (fun n =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ l) ((Set.finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)) h
theorem monoFilterUpwards_2 {A : NumberFieldFinrankCondition_4} {p : Ideal (valuationSubringInProof ι)} {𝓕 : Filter (ι → ℂ)} {μ μ' : PriorityBleLeOfBleEqTrueBleClass ι} (h : SubmoduleTendstoCondition A p 𝓕 μ) (e : ∀ᵐ τ ∂A.P, μ' τ = μ τ) :
    SubmoduleTendstoCondition A p 𝓕 μ' := by
  refine ⟨⟨?_, fun ψ => (h.1.2.1 ψ).congr (e.mono fun τ z => by simp only [z]), fun g n => ?_⟩, fun χ ψ w => (h.2 χ ψ w).congr fun y => ?_⟩
  · filter_upwards [h.1.1, e] with τ a b using b ▸ a
  · filter_upwards [h.1.2.2 g n, e] with τ a b using b ▸ a
  · exact integral_congr_ae (e.mono fun τ z => by simp only [z])
end ErgodicHeights.OneEqSpanAeCondMemTheory
