module
public import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import P.ResidueGeometry.PrimeErrorTerms.AddLeCard
public import P.ResidueGeometry.PrimeErrorTerms.LeOfLtFilterUpwards
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import P.ResidueGeometry.PrimeErrorTerms.ExistsLift
import P.ResidueGeometry.PrimeErrorTerms.ResFilterPrimes
import P.ResidueGeometry.PrimeErrorTerms.Congr

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits Ultralimits.BoundedDegreeCondition

theorem resLim {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (mvPolynomialIff naturalInProof_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalInProof_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SubmoduleZModSmulOnePointData (ζ p) (mvPolynomialIff p.1) (naturalInProof_20 p.1) (S.lam p.1))
    (isOpenMemTarget : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepCondition R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResidueGeometry.ResidueGaussianGeometry p.2, BotStepLinesCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      mvPolynomialIff := mvPolynomialIff, naturalInProof_20 := naturalInProof_20, hTendstoGtLam := lim, hTendstoGtLam_2 := hTendstoGtLam_3, ζ := ζ, lamInProof_3 := zeta,
      rangeInProof_3 := fun α γ a k ε hNeInProof ha hε => SideWindowsTheory.filterPrimesLam lim isOpenMemTarget k hNeInProof ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, SideWindowsTheory.distEqFilterPrimes isOpenMemTarget hE.1 red⟩

theorem filterPrimesIdentity_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C} (hA : d.NumberFieldAlgebraMapCondition C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UltrafilterFilterAtTopUniformOnData) : ∃ S : IndepCondition R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValuationSubringMvPolynomial (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := SideWindowsTheory.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hJU : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJImpl.mono_left R.hU
  have largeImpl : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.hJImpl.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : IndepCondition R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => leCeilPrimes b (R.J i)
      tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJImpl)
      powBoundInProof_15 := largeImpl.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans logBound_17
      lamLeExp := by
        filter_upwards [largeImpl, R.hJImpl.eventually (logLePow_6 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (logBound_87 h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, hValuePos_7 := by nlinarith
      mvPolynomialIff := fun i => zilberPinkHeightsIdentity (R.J i) (Λ (R.J i)), naturalInProof_20 := fun i => subringMembership_3 (R.J i) (Λ (R.J i))
      hTendstoGtLam := hκ.comp hJU, hTendstoGtLam_2 := hκ₁.comp hJU
      ζ := fun p => ζ (R.J p.1) p.2
      lamInProof_3 := filterPrimesSubringMembership hT₁
      rangeInProof_3 := fun α γ a k ε hNeInProof ha hε => filterPrimes_5 hT₁ hκ k hNeInProof ha hε
      lift := fun z hz j => exists_liftImpl hA hb hT₁ hκ hz j }
  have comapSubmodule_3 : ∀ᶠ p in R.filterPrimes, SideWindowsTheory.PrimeNeZeroLamSideData (BoundedDegreeCondition.subringMembership (R.J p.1)) (Λ (R.J p.1)) (leCeilPrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.tendstoFilterPrimes.eventually (filterInProof_3 (R := R) hT), powBoundInProof_316 (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have normLeEval : ∀ᶠ J in atTop, 0 < BoundedDegreeCondition.subringMembership J ∧ BoundedDegreeCondition.subringMembership J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(valueNonneg_19 h.largeImpl).1, (valueNonneg_19 h.largeImpl).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => zetaInProof (BoundedDegreeCondition.subringMembership (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (SideWindowsTheory.tendstoGtAtTop_36 (f := fun J => zilberPinkHeightsIdentity J (Λ J)) (l := fun J => (leCeilPrimes b J : ℝ) ^ 2)
      (g := fun J => zetaInProof (BoundedDegreeCondition.subringMembership J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp hJU
    exact normLeEval.mono fun J h => SideWindowsTheory.sumBound_18 h.1 h.2.1 h.2.2
  have hTendstoGtLam_3 : Tendsto (fun i => zetaInProof_2 (BoundedDegreeCondition.subringMembership (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (SideWindowsTheory.tendstoGtAtTop_36 (f := fun J => subringMembership_3 J (Λ J)) (l := fun J => (leCeilPrimes b J : ℝ))
      (g := fun J => zetaInProof_2 (BoundedDegreeCondition.subringMembership J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp hJU
    refine normLeEval.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := SideWindowsTheory.sumBound_56 h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have isOpenMemTarget : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * BoundedDegreeCondition.subringMembership J ≤ ε :=
      ((tendstoSubringMembership.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [comapSubmodule_3, R.tendstoFilterPrimes.eventually (filterInProof_3 (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.isOpenMemTarget E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := resLim S _ _ (fun p => ζ' (R.J p.1) p.2) lim hTendstoGtLam_3
    (comapSubmodule_3.mono fun _ h => h.lamInProof_3) isOpenMemTarget
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => ValuationSubringMvPolynomial c (zetaInProof (BoundedDegreeCondition.subringMembership (R.J p.1)) (Λ (R.J p.1)))) (comapSubmodule_3.mono fun _ h => h.exact)

end ArithmeticProofFramework.PrimePowerModules
