import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem isEvenlyCoveredToIsEvenlyCovered (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem normLeExp_27 {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (hASImpl : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (hASImpl hx) h2 h

private theorem detIdentityLeNorm {c ζ : Space n} {r : ℝ} (h : ζ ∈ ball c r) :
    detIdentity ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc detIdentity ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem arithmeticMem {U : SpaceMvPolynomialIsCoveringMapOnData X n} {T : ValuationAlgebraMapNatTraceDualData X n} (hT : T.MonoMonotoneFiniteSetoidData U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.mvPolynomialEqAdjoin := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem mulBoundInProof_226 {S G2 NumberFieldIsCMCondition mulBoundInProof_516 B K : ℝ} (hS : 0 ≤ S) (hJImpl : 0 < NumberFieldIsCMCondition) (hB : 0 ≤ B)
    (hsbImpl : G2 * NumberFieldIsCMCondition ≤ B * mulBoundInProof_516) (hj : S * mulBoundInProof_516 ≤ K * NumberFieldIsCMCondition) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ hJImpl
  calc S * G2 * NumberFieldIsCMCondition = S * (G2 * NumberFieldIsCMCondition) := by ring
    _ ≤ S * (B * mulBoundInProof_516) := mul_le_mul_of_nonneg_left hsbImpl hS
    _ = B * (S * mulBoundInProof_516) := by ring
    _ ≤ B * (K * NumberFieldIsCMCondition) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * NumberFieldIsCMCondition := by ring

private theorem expBound_111 {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have hpowImpl : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem eNNRealBound_13 (bGt : ModelCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hV : U.CoeffCondition_4 V J) (mvPolynomialInProof_1019 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (hDerivativeIdentity_2 : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.eNNRealLeMetric (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.eNNRealLeMetric (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := bGt.change n X U V J hU hV
  obtain ⟨-, -, -, hENNRealGt, -⟩ := hcov X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have hform : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext hform
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.eNNRealLeMetric h = U.eNNRealLeMetric (fun z => ‖J z‖ₑ ^ 2 * h z) := hENNRealGt h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 mvPolynomialInProof_1019
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [hDerivativeIdentity_2 x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem sqrtLeENNReal {V : SpaceMvPolynomialIsCoveringMapOnData X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, sNeMass s x ≤ A * Real.exp (k * φ x))
    (detIdentity_104 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + detIdentity (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.eNNRealLeMetric (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * V.charpolyIdentity s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hptImpl : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.charpolyIdentity s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + detIdentity (V.p x) := by unfold detIdentity; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have fMembership : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + detIdentity (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (detIdentity_104 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with hSdef
    have hS : 0 ≤ S := by positivity
    by_cases hzeroImpl : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [hzeroImpl, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) hzeroImpl
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply hzeroImpl
        have : S * (1 + detIdentity (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using fMembership
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply hzeroImpl; rw [h]; simp
    unfold SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity
    set q := sNeMass s x with rangePolynomial_2
    have hq0Impl : 0 ≤ q := by simp only [q, sNeMass, detIdentity]; positivity
    rcases hq0Impl.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hexpImpl : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow hq0Impl (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg hq0Impl, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have hExpEqBy_27 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + detIdentity (V.p x)) ^ (n + 1))⁻¹ := by
      have hNLeP : 0 < (1 + detIdentity (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hNLeP, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + detIdentity (V.p x)) ^ (n + 1)
            = S * (1 + detIdentity (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right fMembership (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + detIdentity (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => hptImpl x x.2.1

private theorem expIdentity_112 (bound : TopologicalSpaceContinuousOn_2) {U : SpaceMvPolynomialIsCoveringMapOnData X n} {T : ValuationAlgebraMapNatTraceDualData X n} {φ : X → ℝ}
    (hU : U.IsConnectedCondition) (hT : T.MonoMonotoneFiniteSetoidData U) (hφ : ContinuousOn φ U.Ω) (hP : T.CharZeroSchemeCondition φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.OpensDifferentiableAtToMulData g →
      U.eNNRealLeMetric (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, hC0Impl, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg hENNRealGt x hx hb hι
  have hBallIdentity_8 : starRingEndEqPadicAlgCl (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [starRingEndEqPadicAlgCl, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have aevalEqEvalEval : starRingEndEqPadicAlgCl (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [hBallIdentity_8]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have hsh := hT.2.2
  have circleMapInProof_4 : (T.V.pull id).IsOpenDifferentiableOnCondition (starRingEndEqPadicAlgCl (T.V.p x) (fun _ => T.r) ∩ T.mvPolynomialEqAdjoin) T.ι := by
    refine ⟨?_, hsh.2.1.mono inter_subset_right, fun ξ hξ => hsh.2.2 ξ hξ.2⟩
    rw [hBallIdentity_8]
    exact isOpen_ball.inter hsh.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (isEvenlyCoveredToIsEvenlyCovered U) hg hENNRealGt (fun _ => hr)
    (arithmeticMem hT hx hb) aevalEqEvalEval circleMapInProof_4 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem expLeNorm_13 (bGt : ModelCondition) (point : TopologicalSpaceCharpolyIdentity) (common : TopologicalSpaceCoeffCondition)
    (bound : TopologicalSpaceContinuousOn_2) {d N c : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {y : X → Space d} {κ : X → ℝ} {T : Fin N → ValuationAlgebraMapNatTraceDualData X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.IsConnectedCondition) (hA : UnivRelativeInequalityAtCondition U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).CharZeroSchemeCondition (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.OpensDifferentiableAtToMulData f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        sNeMass s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).MonoMonotoneFiniteSetoidData U := hA.covers.1
  have hSubmoduleIdentity_9 : ∀ γ, U.CoeffCondition_4 (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := (hSubmoduleIdentity_9 γ).2.2.1
    rw [mvPowerSeriesPderiv] at hx
    exact hx.1
  obtain ⟨mvPolynomialInProof_1019, -, hdenseImpl⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU hSubmoduleIdentity_9
  have hClosureEqHdense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := hdenseImpl X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  obtain ⟨hPoint_6, hPBound_13⟩ := point n
  choose CsImpl hCs using fun i => (hs i).2.2
  choose affineHeightIdeal hAddIdentity_11 using hA.rangeMemNonunits
  choose HasDerivAtCondition pderivInProof_11 using fun γ => hA.eqnCoord γ
  choose numberFieldHeight hSubsetAdjoinIdentity using hA.jacobian
  choose hfholInProof_2 hfholInProof_3 hfholInProof using fun γ => expIdentity_112 bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |CsImpl i| with hAEqAdd
  have hA0Impl : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |hPoint_6| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |affineHeightIdeal γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with coversInProof_2
  have hOneBound_23 : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', hfholInProof_2 γ' * M₀ * |numberFieldHeight γ γ'| with denInProof_12
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (hfholInProof_3 γ') hOneBound_23) (abs_nonneg _)
  set H : ℝ := ∑ γ, |HasDerivAtCondition γ| with hPInProof_3
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with hLogIdentity_4
  refine ⟨K * D, fun x₀ hx₀ hallImpl => ?_⟩
  have hq0Impl : 0 ≤ sNeMass s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases hq0Impl.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, hCovers_7, hInjectiveEqAlgebraMap_2⟩ := hA.covers.2 x₀ hx₀ hallImpl
  have hMemFilterIdentity_2 : x₀ ∈ (T γ).V.Ω := hallImpl γ
  have hCovers : (T γ).V.MvPolynomialEvalCondition := (hSubmoduleIdentity_9 γ).1
  obtain ⟨-, -, -, hcov⟩ := bGt.change n X U (T γ).V (T γ).J hU (hSubmoduleIdentity_9 γ)
  obtain ⟨-, reflInProof_11, -, -, hCovers_6⟩ := hcov X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  have hCovers_2 : ∀ f, U.OpensDifferentiableAtToMulData f → (T γ).V.OpensDifferentiableAtToMulData f := fun f hf => reflInProof_11 f hf
  obtain ⟨F, hF, hF1Impl, -, hAddLeNNReal⟩ := hPBound_13 X (T γ).V (Fin r) s (k : ℝ)⁻¹ hCovers
    (fun i => hCovers_2 _ (hs i).1) (by positivity) x₀ hMemFilterIdentity_2 hq
  set t : ℝ := sNeMass s x₀ ^ (k : ℝ)⁻¹ with htdef
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with hGdef
  have hTIdentity : (T γ).V.OpensDifferentiableAtToMulData (σ γ) := hCovers_2 _ (hA.differentiableAtGtTop γ)
  have hCovers_5 : (T γ).V.OpensDifferentiableAtToMulData G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((hTIdentity O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have hValuationEqOne_4 : ∀ x ∈ (T γ).V.Ω, sNeMass s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [hAEqAdd, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + detIdentity ((T γ).V.p x)) ≤ |affineHeightIdeal γ| * Real.exp (c * U.α x) :=
    fun x hx => (hAddIdentity_11 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hNormGt_2 : (T γ).V.eNNRealLeMetric (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have hToRealEqENNReal : 0 < A := lt_of_le_of_ne hA0Impl fun h0 => by
      have := hValuationEqOne_4 x₀ hMemFilterIdentity_2
      rw [← h0, zero_mul] at this
      linarith
    refine (sqrtLeENNReal s (σ γ) F (Λ) _ U.α hk hToRealEqENNReal (abs_nonneg _) ht (fun x => rfl) hValuationEqOne_4 hpV).trans ?_
    refine (mul_le_mul' le_rfl hAddLeNNReal).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hContDiffEqContDiffId : 1 + detIdentity ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := detIdentityLeNorm hCovers_7
      linarith
    have cardLeOfAddLeRight : t * sNeMass s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [htdef, Real.rpow_neg hq0Impl, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |affineHeightIdeal γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (hPoint_6 * (1 + detIdentity ((T γ).V.p x₀)) ^ n * sNeMass s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * sNeMass s x₀ ^ (-(k : ℝ)⁻¹)) * (hPoint_6 * (1 + detIdentity ((T γ).V.p x₀)) ^ n * |affineHeightIdeal γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|hPoint_6| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |affineHeightIdeal γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [cardLeOfAddLeRight, one_mul, one_mul]
          have hn0Impl : 0 ≤ detIdentity ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : hPoint_6 * (1 + detIdentity ((T γ).V.p x₀)) ^ n ≤ |hPoint_6| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) hContDiffEqContDiffId n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |affineHeightIdeal γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, coversInProof_2]
          exact Finset.single_le_sum (f := fun γ => |hPoint_6| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |affineHeightIdeal γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have hContinuousOnEqBy_2 : ContinuousOn G (T γ).V.Ω := (bGt.fderivIdentity_2 n X (T γ).V hCovers).2.2.2.2.2.1 G hCovers_5
  have hContinuousOnEqBGt_2 : ContinuousOn (σ γ) (T γ).V.Ω := (bGt.fderivIdentity_2 n X (T γ).V hCovers).2.2.2.2.2.1 _ hTIdentity
  have hEquivFunIdentity : G ∈ (T γ).V.countableLeIntermediateField (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨hCovers_5, fun x hx => by simp [hGdef, hF.2.1 x hx], lt_of_le_of_lt hNormGt_2 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := hCovers_6 _ hc₁
  obtain ⟨g, hg, hDerivativeIdentity_2⟩ := hadj G hEquivFunIdentity
  have hNormGt : U.eNNRealLeMetric (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (eNNRealBound_13 bGt hU (hSubmoduleIdentity_9 γ) ?_ hContinuousOnEqBy_2 (hc₁.mono (hVU γ)) hDerivativeIdentity_2) hNormGt_2
    refine measure_mono_null (image_mono ?_) mvPolynomialInProof_1019
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with coversInProof
  have hCovers_3 : (T γ).V.OpensDifferentiableAtToMulData f₁ := fun O τ hτ => ((hTIdentity O τ hτ).pow _).mul (hCovers_5 O τ hτ)
  have hContinuousOnIdentity_11 : ContinuousOn f₁ (T γ).V.Ω := (hContinuousOnEqBGt_2.pow c).mul hContinuousOnEqBy_2
  have hClosureEqBy : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, hCoeffBound_3⟩
    obtain ⟨γ', hxb, hAffineEqEmbedding⟩ := hA.covers.2 x hxU hCoeffBound_3
    have hsbImpl := hfholInProof γ' g (Real.toNNReal M₀) hg.1 hNormGt x (hCoeffBound_3 γ') hxb hAffineEqEmbedding
    rw [Real.coe_toNNReal _ hOneBound_23] at hsbImpl
    have hj := hSubsetAdjoinIdentity γ γ' _ (arithmeticMem (hon γ') (hCoeffBound_3 γ') hxb) x (hCoeffBound_3 γ) hAffineEqEmbedding.symm
    have hJImpl : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (hSubmoduleIdentity_9 γ).2.2.2.2.2.1 x (hCoeffBound_3 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := hDerivativeIdentity_2 x (hCoeffBound_3 γ)
    have key := mulBoundInProof_226 (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) hJImpl
      (mul_nonneg (mul_nonneg (hfholInProof_3 γ') hOneBound_23) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at hsbImpl; exact hsbImpl) hj
    have hNormIdentity_18 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [coversInProof, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have htermImpl : hfholInProof_2 γ' * M₀ * |numberFieldHeight γ γ'| ≤ D := by
      rw [denInProof_12]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', hfholInProof_2 γ' * M₀ * |numberFieldHeight γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (hfholInProof_3 γ') hOneBound_23) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => hfholInProof_2 γ' * M₀ * |numberFieldHeight γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (hfholInProof_3 γ') hOneBound_23) (abs_nonneg _)) (Finset.mem_univ γ')
    have hexpImpl : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hNormIdentity_18]
    refine key.trans ?_
    calc hfholInProof_2 γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (numberFieldHeight γ γ' * Real.exp (c * U.α x))
        = (hfholInProof_2 γ' * M₀ * numberFieldHeight γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [hexpImpl]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ htermImpl) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hfholInProof_3 γ') hOneBound_23)

  have hMonoIdentity_39 := normLeExp_27 hContinuousOnIdentity_11 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans hClosureEqHdense) hClosureEqBy
  have hAddIdentity_133 : f₁ ∈ (T γ).V.isBoundedAtImInftyGtModularForm (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨hCovers_3, fun x hx => by simp [coversInProof, hGdef, hF.2.1 x hx], D, hMonoIdentity_39⟩
  obtain ⟨-, hbdd, -, -⟩ := hCovers_6 _ hc₂
  obtain ⟨fU, hfU, hCovers_8⟩ := hbdd f₁ hAddIdentity_133
  have hContinuousOnEqBGt : ContinuousOn fU U.Ω := (bGt.fderivIdentity_2 n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have hCovers_4 := normLeExp_27 hContinuousOnEqBGt hc₂ (fun x hx => hx.1) hClosureEqHdense fun x hx => by
    rw [hCovers_8 (hx.2 γ)]
    exact hClosureEqBy x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCovers_4 x hx) hK
  · have hArithmeticMemIdentity := arithmeticMem (hon γ) hMemFilterIdentity_2 hCovers_7
    obtain ⟨algebraMapInProof_146, hH⟩ := pderivInProof_11 γ _ hArithmeticMemIdentity
    simp only [Function.comp_apply, hInjectiveEqAlgebraMap_2] at algebraMapInProof_146 hH
    have realInProof_55 : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |HasDerivAtCondition γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have hvalImpl : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [hCovers_8 hMemFilterIdentity_2, coversInProof, hGdef]
      simp only [hF1Impl, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, hvalImpl]
    exact expBound_111 algebraMapInProof_146 realInProof_55 ht

theorem principalBGt : SubalgebraConditionCondition_11 := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have bGt := h.bGt
  have mod := bGt.detIdentityZeroLeOne n X U hU.1
  have hα : U.LinearIndependentCondition U.α := mod.2.2.2.2.2.2.1
  have primeFactorsInProof_6 : ∀ m : ℕ, U.ContinuousOnClosedBallCondition (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (primeFactorsInProof_6 m)).1
  have hPα : ∀ γ, (T γ).CharZeroSchemeCondition U.α := by
    intro γ
    obtain ⟨hch, -, circleMapInProof_4⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.eqnCoord γ⟩
    exact ((bGt.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)).2.1 _ (hA.differentiableAtGtTop γ) _ _ circleMapInProof_4
  have hIsLocalRingEqBy_2 : ∀ (m : ℕ) γ, (T γ).CharZeroSchemeCondition (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := expLeNorm_13 bGt h.point h.common h.fderivIdentity_2 hU hA (hcont _) (hIsLocalRingEqBy_2 _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).MonoMonotoneFiniteSetoidData U := hA.covers.1
  obtain ⟨-, -, hdenseImpl⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have hClosureEqHdense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := hdenseImpl X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  have hscImpl : ∀ i, ContinuousOn (s i) U.Ω := fun i => (bGt.fderivIdentity_2 n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have hContinuousOnEqMod : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (sNeMass s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((hscImpl i).norm.pow 2)
  have hG : ContinuousOn (fun x => sNeMass s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul hContinuousOnEqMod).rexp
  exact h.limit n X U _ _ _ C hU.1 (primeFactorsInProof_6 _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, hClosureEqHdense hx₀⟩

end Arithmetic.MilnorWood.Cone
