module
public import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import P.ResidueGeometry.PrimeErrorTerms.LeCeilPrimes
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Count
import P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
open Ultralimits Ultralimits.BoundedDegreeCondition ResidueGeometry

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr

theorem expBound_2 : windowMass η ≤ η := by
  linarith [Real.add_one_le_exp (windowMass η), CombToNNRealTheory.expLeAdd_2 hη existsCongr]

theorem mulLeSub_2 (hx : 0 < x) : lo η x * windowMass η ≤ hiEnd η x - lo η x := by
  have ratio : hiEnd η x = lo η x * Real.exp (windowMass η) := by
    rw [windowMass, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hiEnd, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (windowMass η)) (CombToNNRealTheory.valuePos_9 existsCongr hx).le]

theorem lamBound_5 (hx : 0 < x) : hiEnd η x ≤ (1 + η) * lo η x := by
  rw [hiEnd, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem powBoundInProof_1671 (hx : 0 < x) : lo η x ^ 2 * windowMass η ≤ (hiEnd η x ^ 2 - lo η x ^ 2) / 2 ∧
    (hiEnd η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * windowMass η) := by
  have a₀ := CombToNNRealTheory.valuePos_9 existsCongr hx
  have h₁ := mulLeSub_2 hη existsCongr hx
  have h₂ := CombToNNRealTheory.subLeAdd_4 hη existsCongr hx
  have h₃ := lamBound_5 hη existsCongr hx
  have s₀ := CombToNNRealTheory.mulLeMulOfNonnegLeftLe hη hx
  have w₀ := CombToNNRealTheory.valueNonneg_31 hη existsCongr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (hiEnd η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ hiEnd η x + lo η x),
      mul_le_mul_of_nonneg_left (show hiEnd η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * windowMass η)]

theorem sumBound_56 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * windowMass η ≤ zetaInProof_2 η Λ ∧
      zetaInProof_2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * windowMass η := by
  rw [zetaInProof_2, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub_2 hη existsCongr (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (CombToNNRealTheory.subLeAdd_4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sumBound_18 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * windowMass η ≤ zetaInProof η Λ ∧
      zetaInProof η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * windowMass η := by
  rw [zetaInProof, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (powBoundInProof_1671 hη existsCongr (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (powBoundInProof_1671 hη existsCongr (hΛ l hl)).2⟩

end Windows

theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + subringMembership J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + subringMembership J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add BoundedDegreeCondition.tendstoSubringMembership).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J hJImpl => div_le_div_of_nonneg_right hJImpl.1 (hl J)
  · exact h.mono fun J hJImpl => (div_le_div_of_nonneg_right hJImpl.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr

theorem nonemptyIffNeEmptyEmpty (hL : 0 < L) (small : 3 * η < 1 - θ) : (cardFactorialLinearIndependent θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := sumLeMul_4 h0 h1 hη existsCongr hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem lowIooSubsetIooSubset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ cardFactorialLinearIndependent θ η L, window η l ⊆ windowRange p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := memImagePosMem h0 h1 hη existsCongr (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem cardBound_21 : (cardFactorialLinearIndependent θ η L).card * windowMass η ≤ 2 := by
  exact (mul_le_mul (cardBound_16 h0 h1 hη existsCongr) (expBound_2 hη existsCongr) (CombToNNRealTheory.valueNonneg_31 hη existsCongr)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure PrimeNeZeroLamSideData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : BotStepLinesCases W n) : Prop where
  lamInProof_3 : SubmoduleZModSmulOnePointData ζ' (zetaInProof η Λ) (zetaInProof_2 η Λ) lam
  exact : ValuationSubringMvPolynomial ζ' (zetaInProof η Λ)
  isOpenMemTarget : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem PrimeNeZeroLamSideData.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ finiteIndexInProof ξ : BotStepLinesCases W n} (h : PrimeNeZeroLamSideData η Λ lam ζ' ζ) (e' : @finiteIndexInProof = @ζ')
    (e : @ξ = @ζ) : PrimeNeZeroLamSideData η Λ lam finiteIndexInProof ξ := by
  subst e' e
  exact h

theorem existsLam {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ} (h : LamSubmoduleCondition 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, window η l ⊆ windowRange p) (card : Λ.card * windowMass η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : ∃ ζ', PrimeNeZeroLamSideData η Λ lam ζ' (tendstoGtElimDistinct 𝒥) := by
  obtain ⟨ζ, zeta, exact, isOpenMemTarget⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := isOpenMemTarget E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem primesRes_3 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}
    (hB : resAtTop d fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResLargeErrData d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          PrimeNeZeroLamSideData (subringMembership J) (Λ J) (leCeilPrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberPinkHeightsIdentity J (Λ J) / (leCeilPrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => subringMembership_3 J (Λ J) / leCeilPrimes b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, coeffInProof_53, hbbImpl⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b hbbImpl
  have hb : b ≠ 0 := by omega
  have largeImpl := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [logLePow_6 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h hJImpl
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := BotStepLinesCases (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, BotStepLinesCases]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := cardFactorialLinearIndependent θ (subringMembership J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), PrimesResLargeErrData d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          PrimeNeZeroLamSideData (subringMembership J) (Λ J) (leCeilPrimes b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, largeImpl, (BoundedDegreeCondition.tendstoSubringMembership.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (tendstoGtLog_6 hb).eventually_ge_atTop 27, below]
      with J hJImpl h3 hs memComplSingletonIff_3 hp
    obtain ⟨hValuePos_3, hLtInProof⟩ := valueNonneg_19 h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := memImagePosMem h0 h1 hValuePos_3 hLtInProof hL
    obtain ⟨𝒥, hK, lifts⟩ := hJImpl (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [hiEnd]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (hlMemImageMem h0 hValuePos_3 hLtInProof hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @tendstoGtElimDistinct _ _ _ _ _ _ _ (𝒥 P h h') ∧ PrimeNeZeroLamSideData (subringMembership J) (Λ J) (leCeilPrimes b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := existsLam (hK P h.1 h.2).2 hValuePos_3.le
            (nonemptyIffNeEmptyEmpty h0 h1 hValuePos_3 hLtInProof hL hs)
            (lowIooSubsetIooSubset h0 h1 hValuePos_3 hLtInProof memComplSingletonIff_3 (by linarith [h.1])) (cardBound_21 h0 h1 hValuePos_3 hLtInProof)
            (lam := leCeilPrimes b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans logBound_17
          exact ⟨(@tendstoGtElimDistinct _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (cardBound_16 h0 h1 hValuePos_3 hLtInProof).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [BoundedDegreeCondition.subringMembership, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, coeffInProof_53, hz, ?_, ?_⟩
  · exact tendstoGtAtTop_51 hb 2 (f := fun J => zilberPinkHeightsIdentity J (Λ J))
      (largeImpl.mono fun J ht => rangeBoundSqNonneg h0 h1 (valueNonneg_19 ht).1 (valueNonneg_19 ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using tendstoGtAtTop_51 hb 1 (f := fun J => subringMembership_3 J (Λ J))
      (largeImpl.mono fun J ht => by
        simpa only [pow_one] using sumLeMul_4 h0 h1 (valueNonneg_19 ht).1 (valueNonneg_19 ht).2
          (pow_pos (by linarith) b))

end ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
