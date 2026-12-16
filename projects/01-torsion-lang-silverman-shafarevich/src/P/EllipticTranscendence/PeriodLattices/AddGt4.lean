import Mathlib
import P.EllipticTranscendence.PeriodLattices.PowBoundInlInr
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.IdealCondition
import P.EllipticTranscendence.PeriodLattices.PeriodPair2
import P.EllipticTranscendence.PeriodLattices.PeriodPair
import P.EllipticTranscendence.PeriodLattices.IsIntegral
import P.EllipticTranscendence.PeriodLattices.BasisLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem powIdentity_330 (l : ℂ) : (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]
    ring
  have hD : (IsogenyEstimates.weierstrassCurveSubmodule l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem submonoidEndIdentity_14 (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ = x := by
  have hdegImpl : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [hdegImpl]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have hAlgebraMapNeZero : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have hl1Impl : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, hAlgebraMapNeZero, hl1Impl, ?_⟩
  rw [powIdentity_330, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ hAlgebraMapNeZero)
    (pow_ne_zero _ (sub_ne_zero.mpr hl1Impl))), mul_one]

theorem powIdentity_561 (σ : ℂ →+* ℂ) (l : ℂ) :
    (IsogenyEstimates.weierstrassCurveSubmodule (σ l)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (σ l)).Δ = σ ((IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ) := by
  rw [powIdentity_330, powIdentity_330]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem lIdentity_31 (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : JInvariantUnlikelyIntersections.P.germInProof L'' = σ (JInvariantUnlikelyIntersections.P.germInProof L') := by
  unfold JInvariantUnlikelyIntersections.P.germInProof
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem unfoldEqInProof_11 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : JInvariantUnlikelyIntersections.P.germInProof L = JInvariantUnlikelyIntersections.P.germInProof L' := by
  obtain ⟨a, b⟩ := JInvariantUnlikelyIntersections.J.PeriodPairLatticeTheory_2.leAntisymmLogEq L L' h
  unfold JInvariantUnlikelyIntersections.P.germInProof
  rw [a, b]

theorem periodPairIdentity_5 (a b : ℂ) (h : 0 < (b / a).im) :
    JInvariantUnlikelyIntersections.P.germInProof (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 a b h) = upperHalfPlaneOfComplex (b / a) :=
  JInvariantUnlikelyIntersections.J.periodPair_13.1 _ h

theorem latticeIff_4 (l : ℂ) (L : PeriodPair) (hc : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • toAffinePoint_19 L l z = 0 := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hc
  have e : toAffinePoint_19 L l ((k : ℂ) * z) = k • toAffinePoint_19 L l z := by
    have := map_nsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L haddImpl) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (hkerImpl _).symm

theorem subringIdentityNeZero (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem lInProof (l : ℂ) (Ls L'' : PeriodPair) (hc : IsogenyEstimates.TranscendenceMethod.lIdentity Ls (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l)
    (hred : IsogenyEstimates.TranscendenceMethod.MatrixIsSymmHermiteHermiteData Ls) (w : ℂ) (hA : LatticeCondition_3 Ls L'' w) (N : ℕ) (hN : 0 < N)
    (complexInProof_7 : (N : ℂ) * w ∈ Ls.lattice) (hminImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ Ls.lattice → N ≤ k) :
    DiscriminantCondition N (JInvariantUnlikelyIntersections.P.germInProof Ls) (JInvariantUnlikelyIntersections.P.germInProof L'') := by
  obtain ⟨P, hP, hDistBound_12⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_22 L''
  have hsub : Ls.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : Ls.ω₁ ∈ Ls.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : Ls.ω₂ ∈ Ls.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with hMdefImpl
  have h0 : Ls.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : Ls.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have hordImpl := IsogenyEstimates.TranscendenceMethod.latticeInProof_3 l Ls P M hc h0 h1
  have himgImpl : IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2 Ls P (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) = IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2 Ls L'' (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) := by
    simp only [IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2, hP]
  rw [himgImpl, arrIdentityEqAddSubgroup l Ls L'' hc w hA, IsogenyEstimates.valuationIdentity, Nat.card_zmultiples] at hordImpl
  have hao : addOrderOf (toAffinePoint_19 Ls l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(latticeIff_4 l Ls hc w N).1 complexInProof_7, fun m hm hm0 h => ?_⟩
    exact absurd (hminImpl m hm0 ((latticeIff_4 l Ls hc w m).2 h)) (not_le.2 hm)
  rw [hao] at hordImpl
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := IsogenyEstimates.TranscendenceMethod.periodPair_23 Ls P M h0 h1 ⟨w, hwP, fun k hk complexInProof_8 => hordImpl ▸ hminImpl k hk complexInProof_8⟩
  have hP1 := subringIdentityNeZero P hDistBound_12.1
  have hL1Impl := subringIdentityNeZero Ls hred.1
  set z := Ls.ω₂ / Ls.ω₁ with ratFunc_83
  set z' := P.ω₂ / P.ω₁ with hSubmoduleMatrixIdentity_3
  have hz : z * Ls.ω₁ = Ls.ω₂ := div_mul_cancel₀ _ hL1Impl
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have hreImpl := congrArg Complex.re key
  have himImpl := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hreImpl himImpl
  have hDiagonalEqDet : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * himImpl + ((n0 : ℝ) * z'.im) * hreImpl
  have hpos : 0 < M.det := by
    have hNeInProof : M.det ≠ 0 := by
      intro h
      rw [h] at hordImpl
      simp at hordImpl
      omega
    have hvImpl : 0 < z'.im := hDistBound_12.1
    have hb : 0 < z.im := hred.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt hvImpl
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [hDiagonalEqDet] at hNeInProof ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with hgdef
  have hDetIdentity_11 : g.det = M.det := by
    rw [hDiagonalEqDet]
    simp [g, Matrix.det_fin_two_of]
    ring
  have naturalInProof_41 : DetCondition g z' z := by
    refine ⟨hDetIdentity_11 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := JInvariantUnlikelyIntersections.J.nPosHyNPos_2 g z' z hDistBound_12.1 naturalInProof_41
  have hcont : JInvariantUnlikelyIntersections.J.mvPolynomialEqSubtype g = 1 := by
    apply hprim
    have dA : ((JInvariantUnlikelyIntersections.J.mvPolynomialEqSubtype g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have dBImpl : ((JInvariantUnlikelyIntersections.J.mvPolynomialEqSubtype g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have hGcdDvdLeftIdentity := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have hGcdDvdRightIdentity_2 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have hMulLeMulOfNonnegLeftIdentity_4 := dBImpl.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have hGcdDvdRightIdentity := dBImpl.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact hGcdDvdRightIdentity
    · exact hMulLeMulOfNonnegLeftIdentity_4
    · exact hGcdDvdRightIdentity_2
    · exact hGcdDvdLeftIdentity
  have hN' : (g.det / ((JInvariantUnlikelyIntersections.J.mvPolynomialEqSubtype g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, hDetIdentity_11]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [JInvariantUnlikelyIntersections.J.periodPair_13.1 Ls hred.1, ← unfoldEqInProof_11 P L'' hP, JInvariantUnlikelyIntersections.J.periodPair_13.1 P hDistBound_12.1]
  exact JInvariantUnlikelyIntersections.J.hyNPos_2 _ _ _ hR

theorem eqZeroOrPosExfalso (hTR : JInvariantUnlikelyIntersections.G.PeriodPairLatticeCondition_8) : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNBound_5 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hlj⟩ := submonoidEndIdentity_14 (discriminantInProof τ)
  obtain ⟨L, -, hc⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : JInvariantUnlikelyIntersections.P.germInProof (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ) = discriminantInProof τ := by
    rw [periodPairIdentity_5, div_one, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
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
    rw [← unfoldEqInProof_11 _ _ hLogLeJ, periodPairIdentity_5, hq, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
  have algebraMapInProof_146 : σ l ≠ 0 := (map_ne_zero σ).mpr hAlgebraMapNeZero
  have hσ1 : σ l ≠ 1 := fun h => hl1Impl (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨Ls, hPeriodPair_3, hcs⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 (σ l) algebraMapInProof_146 hσ1
  obtain ⟨-, -, hsurj⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice (σ l) Ls hcs
  obtain ⟨w'', hw''⟩ := hsurj (toAffinePoint_15 σ l (toAffinePoint_19 L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ Ls.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [latticeIff_4 (σ l) Ls hcs, latticeIff_4 l L hc]
    change k • IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 Ls (IsogenyEstimates.arrIdentity (σ l)) (IsogenyEstimates.weierstrassCurveSubmodule (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (injectiveInProof_78 σ l)]
  obtain ⟨L'', hInlEqBy_2⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 Ls w'' N hN ((key N).2 complexInProof_7)
  obtain ⟨h2, h3⟩ := hTR σ l L Ls hc hcs (s / N) N hN complexInProof_7 L' hL' w'' hw'' L'' hInlEqBy_2
  have hR := lInProof (σ l) Ls L'' hcs hPeriodPair_3 w'' hInlEqBy_2 N hN ((key N).2 complexInProof_7)
    (fun k hk complexInProof_8 => hminImpl k hk ((key k).1 complexInProof_8))
  rwa [lIdentity_31 σ L' L'' h2 h3, hDiscriminantIdentity_2, JInvariantUnlikelyIntersections.J.periodPair_13.2.1 Ls (σ l) hcs, powIdentity_561, hlj] at hR

end

end JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem addGt_6 : CardMvPolynomialCondition_5 := FiniteZmultiplesMapZmultiplesTheory.eqZeroOrPosExfalso powBoundInlInr

end JInvariantUnlikelyIntersections.G
