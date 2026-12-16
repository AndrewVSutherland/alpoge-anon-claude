import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.AddGt4
import P.EllipticTranscendence.PeriodLattices.Nonsingular
import P.EllipticTranscendence.PeriodLattices.AddGt3
import P.EllipticTranscendence.PeriodLattices.WL
import P.EllipticTranscendence.PeriodLattices.RangeCast
import P.EllipticTranscendence.IsogenyEstimates.WeierstrassCurve

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

noncomputable section

theorem unfoldPowLePowLeftLe_4 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (IsogenyEstimates.CutOutInWeightContainsSpecial A B m : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B n : ℝ) := by
  unfold IsogenyEstimates.CutOutInWeightContainsSpecial
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem eqZeroOrPosExfalso_2 : JInvariantUnlikelyIntersections.G.MvPolynomialIdealCondition := by
  intro A B hA hU F hF x y N hx hy isCM_5 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNBound_5 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hlj, F', hFinrankIdentity_7, hHFInProof_6, hAlgebraMapDiscriminant, hMvPolynomialEqBy_2⟩ := JInvariantUnlikelyIntersections.G.algebraMapInProof_24 F hF (discriminantInProof τ) hx
  obtain ⟨L, -, hc⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : JInvariantUnlikelyIntersections.P.germInProof (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ) = discriminantInProof τ := by
    rw [JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.periodPairIdentity_5, div_one, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
  have hjL : JInvariantUnlikelyIntersections.P.germInProof L = discriminantInProof τ := (JInvariantUnlikelyIntersections.J.periodPair_13.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hBaseChangeIdentity_2⟩ := JInvariantUnlikelyIntersections.J.periodPair_13.2.2 _ L (hj0.trans hjL.symm)
  have adjoinMembership_4 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ).lattice : Set ℂ) := by
      rw [hBaseChangeIdentity_2]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNBound_5
  have complexInProof_7 : (N : ℂ) * (s / N) ∈ L.lattice := (adjoinMembership_4 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hminImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk complexInProof_8
    obtain ⟨m, n, e⟩ := (adjoinMembership_4 _).1 complexInProof_8
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have e3Impl : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := JInvariantUnlikelyIntersections.J.PeriodPairLatticeTheory_2.aIdentity_31 τ e3Impl
    have hk' : (k : ℤ) = N * m := by linarith
    have reflInProof_9 : (0 : ℤ) < N := by exact_mod_cast hN
    have hLogLeZ_2 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L (s / N) N hN complexInProof_7
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hLogLeJ : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (adjoinMembership_4 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (adjoinMembership_4 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hDiscriminantIdentity_2 : JInvariantUnlikelyIntersections.P.germInProof L' = discriminantInProof τ' := by
    rw [← JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.unfoldEqInProof_11 _ _ hLogLeJ, JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.periodPairIdentity_5, hq, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
  have hLattice_2 : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hNeInProof
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact hNeInProof ⟨n, rfl⟩
    exact isCM_5 (hjL ▸ (JInvariantUnlikelyIntersections.J.hyNPos_6 _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory.stabInProof_19 JInvariantUnlikelyIntersections.G.powBoundInlInr F' l hHFInProof_6 L hc hLattice_2 (s / N) N hN complexInProof_7 L' hL'
    (by rw [hDiscriminantIdentity_2]; exact hFinrankIdentity_7 hy)
  have hao : addOrderOf (toAffinePoint_19 L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.latticeIff_4 l L hc _ N).1 complexInProof_7,
      fun m hm hm0 h => ?_⟩
    exact absurd (hminImpl m hm0 ((JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.latticeIff_4 l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, hHFInProof_6⟩
  have hst : IsogenyEstimates.AddOrderOfAlgebraicClosureCondition (IsogenyEstimates.weierstrassCurveSubmodule lF) N :=
    JInvariantUnlikelyIntersections.G.nonsingularInProof F' hAlgebraMapDiscriminant lF hAlgebraMapNeZero hl1Impl (toAffinePoint_19 L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have hAlgebraMapIdentity_12 : (IsogenyEstimates.weierstrassCurveSubmodule (lF : ℂ)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (lF : ℂ)).Δ = discriminantInProof τ := hlj
  have hno : AlgebraicClosurePeriodPairCondition (IsogenyEstimates.weierstrassCurveSubmodule lF) := JInvariantUnlikelyIntersections.G.addGt_110 F' hAlgebraMapDiscriminant lF (by rw [hAlgebraMapIdentity_12]; exact isCM_5)
  have : NumberField F' := {}
  have hΔ : (IsogenyEstimates.weierstrassCurveSubmodule lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory.analyticAtEqAlgebraMap, (powIdentity_169 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hAlgebraMapNeZero)) (pow_ne_zero _ this) e
  have : (IsogenyEstimates.weierstrassCurveSubmodule lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := JInvariantUnlikelyIntersections.G.weierstrassCurve_14 A B hA hU F' (IsogenyEstimates.weierstrassCurveSubmodule lF) N hno hst
  refine htop.trans ?_
  unfold injectiveNeSubmatrix
  have hk := unfoldPowLePowLeftLe_4 (by linarith : (0 : ℝ) ≤ A) B hMvPolynomialEqBy_2
  have h0 : (0 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have hUnfoldIdentity_26 : (0 : ℝ) ≤ IsogenyEstimates.isElliptic_2 := by unfold IsogenyEstimates.isElliptic_2; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (IsogenyEstimates.k1Impl + 2)
  have h2 : 2 * IsogenyEstimates.isElliptic_2 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (Module.finrank ℚ F') : ℝ) ^ (IsogenyEstimates.k1Impl + 2) ≤
      2 * IsogenyEstimates.isElliptic_2 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ F) : ℝ) ^ (IsogenyEstimates.k1Impl + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * IsogenyEstimates.isElliptic_2)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

namespace JInvariantUnlikelyIntersections.G

theorem latticeInProof_4 : MvPolynomialIdealCondition := MaxSynthPendingDepthMapTheory.eqZeroOrPosExfalso_2

end JInvariantUnlikelyIntersections.G
