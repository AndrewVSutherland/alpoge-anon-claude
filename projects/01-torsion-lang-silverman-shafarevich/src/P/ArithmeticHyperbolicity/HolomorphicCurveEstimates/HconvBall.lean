import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.VolumeLeENNReal
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.TendstoGt
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallLeENNReal2
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.BallBound2
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallLePow

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open Arithmetic.Hyperbolic.LintegralBiUnionMeasureBiUnionLeTheory Arithmetic.Hyperbolic.TendstoNhdsWithinNhdsMeasurableOfTheory Arithmetic.Hyperbolic.ContinuousOfTsupportSubsetTsupportTheory Arithmetic.Hyperbolic.ContinuousOfTsupportExistsLtSubsetTheory Arithmetic.Hyperbolic.MulContinuousOnOfSubsetTsupportTheory


private theorem lLeC {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, hk1Impl, hk2Impl⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem unfoldFderivEq_3 {n : ℕ} {f g : Space n → ℝ} {z : Space n} (h : f =ᶠ[𝓝 z] g) :
    fderivInProof_6 f z = fderivInProof_6 g z := by
  unfold fderivInProof_6 fderivInProof
  rw [h.fderiv.fderiv_eq]

private theorem mulBoundInProof_316 {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem contDiffAtInProof_4 {n : ℕ} {f : Space n → ℝ} {x : Space n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem valueNonneg_221 {n : ℕ} {f : Space n → ℝ} {x : Space n} (h : ∀ v, 0 ≤ fderivInProof f x v) :
    0 ≤ fderivInProof_6 f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem xMemBall {n : ℕ} {x y : Space n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem hconvBall : LiftPositivityCondition_2 := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, hsmImpl⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, hVolume_2, hC₂⟩ :=
    ballLeENNReal_3 y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, hValuePos_31⟩ := ballLePow hL hG hρ
  obtain ⟨C₄, hBallBound_3, hValueNonneg_45⟩ := ballBound_4 hρ
  have hcb : ∀ (x : Space n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have hIntermediateFieldEqTop_6 : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVolume_2)
  set B : Set (Space n) := ball y₀ (r / 2) with hB
  have hToRealEqENNReal_2 : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hVolumeEqENNReal : 0 < (volume B).toReal := ENNReal.toReal_pos hToRealEqENNReal_2.ne' hBtop
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := by positivity
  have hENNRealEqBy_4 : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_mul hLtOfLtOfLeIdentity_4.le, hΛ, div_mul_cancel₀ _ hVolumeEqENNReal.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hIntermediateFieldEqTop_6).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with cardInProof_135
  have hENNRealNeTop_2 : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hBallBound_3 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with hValueNonneg_27
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have hDivPosIdentity_2 : ∀ k, 0 < ε k := fun k => by positivity
  have hMulLeOfLeOneLeftIdentity : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hOneLeMul_9 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hDivPosIdentity_2 k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → Space n → ℝ := fun k => arithmeticHyperbolic ρ (ε k) w with hvImpl
  have zMod_270 : ∀ k, ∀ x : Space n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ fderivInProof (v k) x u := fun k x hx =>
    hsmImpl (ε k) (hDivPosIdentity_2 k) x (hcb x _ _ hx (by linarith [hMulLeOfLeOneLeftIdentity k]))
  set f : ℕ → Space n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (fderivInProof_6 (v k) z) with hf
  set supportLeLog : ℕ → Set (Space n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with eNNRealOfReal_15
  have hUnivGtGood : ∀ k, ENNReal.ofReal Λ * volume (supportLeLog k) ≤ K := by
    intro k
    refine (volumeLeENNReal (f k) (supportLeLog k) _ _ fun y hy => hy.2).trans
      (mulBoundInProof_316 ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => contDiffAtInProof_4 (zMod_270 k x hx).1) (fun x hx => ?_)
      (fun x hx => valueNonneg_221 (zMod_270 k x hx).2.2)
    refine bBound_13 hρ (hDivPosIdentity_2 k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [hMulLeOfLeOneLeftIdentity k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (Space n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    arithmeticHyperbolic ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ'}
    with hGdef
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ supportLeLog k := by
    intro y hy hPowEqAeval
    have hyr : dist y y₀ < r / 2 := hy
    by_contra logHeightLeFinrank
    rw [Filter.not_eventually] at logHeightLeFinrank
    apply hPowEqAeval
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have evalIdentity_510 : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (fderivInProof_6 (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine logHeightLeFinrank.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (fderivInProof_6 (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => arithmeticHyperbolic ρ s (v k) y - v k y) atTop
          (𝓝 (arithmeticHyperbolic ρ s w y - w y)) := by
        have h1 : (fun k => arithmeticHyperbolic ρ s (v k) y) = fun k => arithmeticHyperbolic ρ (ε k) (arithmeticHyperbolic ρ s w) y :=
          funext fun k => hmeasMeasurableEq hρ isOpen_ball hw.1.1 hb hs0 (hDivPosIdentity_2 k)
            (hcb y _ _ hyr (by linarith [hMulLeOfLeOneLeftIdentity k]))
        have h2 : Tendsto (fun k => arithmeticHyperbolic ρ s (v k) y) atTop (𝓝 (arithmeticHyperbolic ρ s w y)) := by
          rw [h1]
          refine (tendstoGt_26 hρ (δ := r / 10) (by positivity) ?_).comp hOneLeMul_9
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (hsmImpl s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp hOneLeMul_9)
      have hle := lLeC hlim (evalIdentity_510.mono fun k hk => hValuePos_31 (v k) y s Λ hs0 hLtOfLtOfLeIdentity_4.le
        (fun z hz => contDiffAtInProof_4 (zMod_270 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (zMod_270 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have hByIdentity_324 : ∃ᶠ k in atTop, fderivInProof_6 (arithmeticHyperbolic ρ s (v k)) z ≤ Λ₂ := by
        refine evalIdentity_510.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have hVtop : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := hValueNonneg_45 (v k) z s hs0
          (fun x hx => contDiffAtInProof_4 (zMod_270 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => valueNonneg_221 (zMod_270 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (fderivInProof_6 (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [volumeEqENNReal_3 y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (fderivInProof_6 (arithmeticHyperbolic ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              mulBoundInProof_316 h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal hENNRealNeTop_2).1 ((ENNReal.mul_le_mul_iff_left hV0 hVtop).1 h4)
      have hlim : Tendsto (fun k => fderivInProof_6 (arithmeticHyperbolic ρ s (v k)) z) atTop
          (𝓝 (fderivInProof_6 (arithmeticHyperbolic ρ s w) z)) := by
        have heq : ∀ k, fderivInProof_6 (arithmeticHyperbolic ρ s (v k)) z =
            arithmeticHyperbolic ρ (ε k) (fderivInProof_6 (arithmeticHyperbolic ρ s w)) z := by
          intro k
          rw [unfoldFderivEq_3 (g := arithmeticHyperbolic ρ (ε k) (arithmeticHyperbolic ρ s w)) ?_,
            fderivIdentity_29 hρ (hDivPosIdentity_2 k) (fun x hx => contDiffAtInProof_4 (hsmImpl s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, hMulLeOfLeOneLeftIdentity k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact hmeasMeasurableEq hρ isOpen_ball hw.1.1 hb hs0 (hDivPosIdentity_2 k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [hMulLeOfLeOneLeftIdentity k]))
        simp_rw [heq]
        refine (tendstoGt_26 hρ (δ := r / 100) (by positivity)
          (continuousOnFderiv isOpen_ball fun x hx => contDiffAtInProof_4 (hsmImpl s hs0 x ?_).1)).comp hOneLeMul_9
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (lLeC hlim hByIdentity_324).trans (le_max_right _ _)
  set A : ℕ → Set (Space n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), supportLeLog k with hA
  have monotoneInProof_95 : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases hPowEqAeval : y ∈ G
    · exact Or.inl hPowEqAeval
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy hPowEqAeval)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [monotoneInProof_95.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (mulBoundInProof_316 (measure_mono fun y hy => ?_) _).trans (hUnivGtGood N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro hG0Impl
  have hBle : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [hG0Impl, zero_add]
  exact lt_irrefl _ (hENNRealEqBy_4.trans_le ((mulBoundInProof_316 hBle _).trans hUnion))


end Arithmetic.Hyperbolic
