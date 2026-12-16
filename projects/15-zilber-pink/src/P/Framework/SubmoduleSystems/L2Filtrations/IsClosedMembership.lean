module

public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.Framework.SubmoduleSystems.L2Filtrations.DistIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction

theorem distEvalIffEq (x y : L2Filtration L) : x ⊞₂ y = convolution x y := by
  have hx : dist (dilate (1 / 2) (convolution x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact IntegralMapAemeasurableTheory.distIdentity_70 x y
  have hy : dist (dilate (1 / 2) (convolution x y)) y = 1 / 2 * dist x y := by
    rw [convolution_comm, dist_comm, dist_comm x y]; exact IntegralMapAemeasurableTheory.distIdentity_70 y x
  have h := IsCompleteCAT0.distBound_20 x y (dilate (1 / 2) (convolution x y))
  rw [hx, hy] at h
  have hm : IsCompleteCAT0.mid x y = dilate (1 / 2) (convolution x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := dilate (1 / 2) (convolution x y)) (y := IsCompleteCAT0.mid x y)])).symm
  change (2 : ℝ≥0) • IsCompleteCAT0.mid x y = convolution x y
  rw [hm, arithmeticActionLeftMulMatrix, ← evalIffIdentity_2]
  norm_num [evalIffEqX]

theorem stepEqIcc (x y : L2Filtration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [distEvalIffEq, stepEqIio_2]

theorem lowIdentity (x y : L2Filtration L) : conePairing x y = ∫ p, p.1 * p.2 ∂jointRankMeasure x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = mixedMoment x y
  rw [IntegralMapAemeasurableTheory.distIdentity_76, IntegralMapAemeasurableTheory.distIdentity_76, IntegralMapAemeasurableTheory.distEqAdd_4]
  ring

theorem measureIdentity_9 (x y : L2Filtration L) : (x ⊞₂ y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [distEvalIffEq]; exact addIdentity_60 x y

theorem ioiDegBound_3 (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [distEvalIffEq]
  exact degBoundInProof_2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem lipschitzWithGtLam (A : ℝ≥0) : LipschitzWith 1 (truncate A : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitzWithGtLam A

theorem distEqMax (A : ℝ≥0) (x : L2Filtration L) :
    dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure :=
  IntegralMapAemeasurableTheory.distEqMax A x

theorem distLeMul {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) :=
  IntegralMapAemeasurableTheory.distLeMul hδ x

theorem ioiDegBound (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [distEvalIffEq]
  exact ⟨degBoundInProof_2 deg P h0 sup hx hy hx' hy', stepMemS hx hx' hy'⟩

theorem boxInclusion {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [distEvalIffEq, distEvalIffEq]
  intro c
  rw [stepEqIio_2, stepEqIio_2]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem prodIdentity_7 (x y : L2Filtration L) : jointRankMeasure x (x ⊞₂ y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [distEvalIffEq]; exact evalIffEqMeasure x y

theorem natAbsIdentity_2 (x y : L2Filtration L) (c : ℝ) : x.shift c ⊞₂ y = (x ⊞₂ y).shift c := by
  rw [distEvalIffEq, distEvalIffEq]
  refine L2Filtration.ext (funext fun d => ?_)
  simp only [natAbsEqStep, stepEqIio_2]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem constEqNatAbs (x : L2Filtration L) (c : ℝ) : x ⊞₂ const c = x.shift c := by
  have hc : (const c : L2Filtration L) = (const 0 : L2Filtration L).shift c :=
    L2Filtration.ext (funext fun a => by simp only [natAbsEqStep, constEqBot, sub_nonpos])
  rw [hc, boxMidIdentityEq, natAbsIdentity_2, ← constIdentity_2, xIdentity]

theorem monotoneIdEqX (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [comp_step]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem maxMinEq (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : t • x = comp _ h x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [arithmeticActionLeftMulMatrix, zModEqCone, comp_step]
  split_ifs with ht
  · subst ht
    rw [constEqBot]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem stepIdentityLeMaxLeftEq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) :
    truncate A x = comp _ h x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity, comp_step]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem distEqIntegral (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x : L2Filtration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.rankMeasure :=
  IntegralMapAemeasurableTheory.distEqIntegral φ ψ hφ hψ x

theorem lipschitzWithInProof_4 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitzWithInProof_4 h hK

theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) :=
  IntegralMapAemeasurableTheory.tendstoGeAtTop x

theorem distLeMul_4 {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.shift δ)
    (h₂ : y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := IntegralMapAemeasurableTheory.distLeMul_4 hδ h₁ h₂

theorem isClosedBound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := IntegralMapAemeasurableTheory.isClosedBound

theorem isClosedMembership {S : Set L} (hS : RealValuedLattice.isAlgClosedIsLocalRing S ⊆ S) :
    IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} :=
  IntegralMapAemeasurableTheory.isClosedMembership hS

private theorem subMembershipIdentity {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) : PrimesPminLogPminData (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.rankLePow
  obtain ⟨D, hD⟩ := hψ.rankLePow
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem cNonneg {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem cNonnegMono {φ k : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hk : PrimesPminLogPminData k) : PrimesPminLogPminData (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.rankLePow
  obtain ⟨D, hD⟩ := hk.rankLePow
  have hC0Impl := cNonneg hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) hC0Impl, mul_nonneg hC0Impl (abs_nonneg a)]

private theorem mulGt_9 {e : ℝ} (he : 0 ≤ e) : PrimesPminLogPminData fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem addEqT_3 {F : ℝ → ℝ} (hF : PrimesPminLogPminData F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, PrimesPminLogPminData k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have hupImpl : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, hupImpl s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (hupImpl s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨hq1Impl, hq2Impl⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) hq1Impl) h1, h2.trans (max_le hK hq2Impl)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem iSupEq {φ φ' : ℝ → ℝ} {h : PrimesPminLogPminData φ} {h' : PrimesPminLogPminData φ'} (e : φ = φ') (V : L2Filtration L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem computableInProof_44 {f g : ℝ → ℝ} (hf : PrimesPminLogPminData f) (hg : PrimesPminLogPminData g) (hgf : PrimesPminLogPminData (g ∘ f)) (V : L2Filtration L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [comp_step]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem integrableEqMeasure (V z : L2Filtration L) {f : ℝ → ℝ} (hf : PrimesPminLogPminData f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (jointRankMeasure V z) ∧
      conePairing (comp f hf V) z = ∫ p, f p.1 * p.2 ∂jointRankMeasure V z := by
  have hl : jointRankMeasure (comp f hf V) z = (jointRankMeasure V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← monotoneIdEqX IntegralMapAemeasurableTheory.monotoneId z]
    rw [measureIdentity_10]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (jointRankMeasure V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((jointRankMeasure V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := IntegralMapAemeasurableTheory.integrableGtGaussianReal (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [lowIdentity, hl, integral_map hm hg]

private theorem matrixIdentity_913 (V z : L2Filtration L) {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ)
    (h : PrimesPminLogPminData (φ + ψ)) :
    conePairing (comp φ hφ V) z + conePairing (comp ψ hψ V) z = conePairing (comp (φ + ψ) h V) z := by
  obtain ⟨i1Impl, e1⟩ := integrableEqMeasure V z hφ
  obtain ⟨i2Impl, e2⟩ := integrableEqMeasure V z hψ
  rw [e1, e2, (integrableEqMeasure V z h).2, ← integral_add i1Impl i2Impl]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem addIdentity_330 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : conePairing a w + conePairing b w = conePairing w w := matrixIdentity_913 x w hφ hψ h
  have ha : conePairing a a + conePairing b a = conePairing w a := matrixIdentity_913 x a hφ hψ h
  have hb : conePairing a b + conePairing b b = conePairing w b := matrixIdentity_913 x b hφ hψ h
  have := matrixEqPow a; have := matrixEqPow b; have := matrixEqPow w; have := powEqMatrix a b
  have := matrixIdentity a w; have := matrixIdentity b w; have := matrixIdentity b a
  have e : radius (a ⊞₂ b) ^ 2 = radius w ^ 2 := by linarith
  refine (wIdentity ?_ ?_).symm
  · nlinarith [valueNonneg w, valueNonneg (a ⊞₂ b)]
  · linarith

private theorem measureIdentity_53 (V x : L2Filtration L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂jointRankMeasure V x = ∫ p, G p.1 ∂jointRankMeasure V V := by
  have h0 : PrimesPminLogPminData fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : L2Filtration L, ∫ p, G p.1 ∂jointRankMeasure V y = ∫ p, G p.1 ∂jointRankMeasure V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := L2Filtration.ext (funext fun a => by
      rw [comp_step, comp_step]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : jointRankMeasure V (comp _ h0 y) = (jointRankMeasure V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← monotoneIdEqX IntegralMapAemeasurableTheory.monotoneId V]
      rw [measureIdentity_10]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem matrixIdentity_905 (W x : L2Filtration L) {g : ℝ → ℝ} (hg : PrimesPminLogPminData g) :
    conePairing (comp g hg W) (W ⊞₂ x) = conePairing (comp g hg W) W + conePairing (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨i1Impl, e1⟩ := integrableEqMeasure W (W ⊞₂ x) hg
  obtain ⟨i2Impl, e2⟩ := integrableEqMeasure W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (jointRankMeasure W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((jointRankMeasure W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [prodIdentity_7] at i1Impl e1
  rw [integral_map hm hf] at e1
  have i1' := (integrable_map_measure hf hm).1 i1Impl
  have i3Impl : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (jointRankMeasure W x) :=
    (i1'.sub i2Impl).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂jointRankMeasure W W = ∫ p, g p.1 * p.1 ∂jointRankMeasure W x := by
    have := measureIdentity_53 W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, measureIdentity_12, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (integrableEqMeasure W W hg).2, hW, ← integral_add i3Impl i2Impl]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem matrixIdentity_15 (y z : L2Filtration L) : conePairing y (y ⊞₂ z) = radius y ^ 2 + conePairing y z := by
  have := integrableOnEqIoi y (y ⊞₂ z)
  rw [distIdentity_4, powEqMatrix] at this
  linarith

private theorem monotoneIdAddIdentityEq (W x : L2Filtration L) {g : ℝ → ℝ} (hg : PrimesPminLogPminData g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have hidImpl : PrimesPminLogPminData (g + id) := subMembershipIdentity hg IntegralMapAemeasurableTheory.monotoneId
  have hcWImpl := addIdentity_330 g id hg IntegralMapAemeasurableTheory.monotoneId hidImpl W
  rw [monotoneIdEqX] at hcWImpl
  have haddImpl : ∀ z, conePairing (comp g hg W ⊞₂ W) z = conePairing (comp g hg W) z + conePairing W z := fun z => by
    rw [hcWImpl, ← matrixIdentity_913 W z hg IntegralMapAemeasurableTheory.monotoneId hidImpl, monotoneIdEqX]
  set c := comp g hg W
  have hS : conePairing c (W ⊞₂ x) = conePairing c W + conePairing c x := matrixIdentity_905 W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : radius s ^ 2 =
      radius c ^ 2 + radius W ^ 2 + radius x ^ 2 + 2 * conePairing W x + 2 * conePairing c W + 2 * conePairing c x := by
    rw [powEqMatrix, powEqMatrix, hS]; ring
  have e2 : radius (c ⊞₂ W ⊞₂ x) ^ 2 =
      radius c ^ 2 + radius W ^ 2 + 2 * conePairing c W + radius x ^ 2 + 2 * (conePairing c x + conePairing W x) := by
    rw [powEqMatrix, powEqMatrix, ← haddImpl]
  refine wIdentity ?_ ?_
  · nlinarith [valueNonneg s, valueNonneg (c ⊞₂ W ⊞₂ x)]
  · have a1 := haddImpl s
    have a2 : conePairing c s = radius c ^ 2 + conePairing c (W ⊞₂ x) := matrixIdentity_15 c _
    have a3 := matrixBound W c (W ⊞₂ x)
    have a4Impl := matrixIdentity_15 W x
    have ackBound_2 := matrixBound x c (W ⊞₂ x)
    have ackBound_3 : conePairing x (W ⊞₂ x) = radius x ^ 2 + conePairing x W := by rw [boxMidIdentityEq]; exact matrixIdentity_15 x W
    have := matrixIdentity s (c ⊞₂ W); have := matrixIdentity s x; have := matrixIdentity W c
    have := matrixIdentity x c; have := matrixIdentity x W
    rw [e2]
    linarith

private theorem heNNRealEq {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (V x : L2Filtration L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have heImpl : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := mulGt_9 heImpl.le
  have hF : PrimesPminLogPminData (ψ + fun t => (e : ℝ) * t) := subMembershipIdentity hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [maxMinEq e hl V]; exact addIdentity_330 ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := addEqT_3 hψ heImpl
  have hCommRingCatIdentity := cNonnegMono hφ hk
  have hfunImpl : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) hCommRingCatIdentity (comp _ hF V) := by
    rw [computableInProof_44 hF hCommRingCatIdentity (cNonnegMono hCommRingCatIdentity hF)]; exact iSupEq hfunImpl.symm V
  rw [hbe, ha]
  exact monotoneIdAddIdentityEq _ x hCommRingCatIdentity

theorem addIdentity_235 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← addIdentity_330 φ ψ hφ hψ h V]
  have key := heNNRealEq hφ hψ V x
  have cbImpl : ∀ {f g : ℝ≥0 → L2Filtration L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => continuousGt.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    RadialMetricAction.continuousGe.comp₂ continuous_id continuous_const
  have hContinuousConstIdentity := cbImpl (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((cbImpl continuous_const (cbImpl hContinuousConstIdentity continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((cbImpl (cbImpl continuous_const hContinuousConstIdentity) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [RadialMetricAction.valueEqZero_3, boxEqTop] at this

end L2Filtration

end ArithmeticProofFramework
