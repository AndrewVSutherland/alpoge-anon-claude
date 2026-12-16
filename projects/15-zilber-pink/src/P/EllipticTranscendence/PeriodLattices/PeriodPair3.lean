import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.WeierstrassP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

open WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

theorem addIffLattice (l : ℂ) (L : PeriodPair) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) :
    (∀ a b : ℂ, toAffinePoint_19 L l (a + b) = toAffinePoint_19 L l a + toAffinePoint_19 L l b) ∧
      (∀ z : ℂ, toAffinePoint_19 L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (toAffinePoint_19 L l) :=
  IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L h

theorem mulIdentity_259 (l : ℂ) (L : PeriodPair) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (k : ℤ)
    (z : ℂ) : toAffinePoint_19 L l ((k : ℂ) * z) = k • toAffinePoint_19 L l z := by
  have := map_zsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L (addIffLattice l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem latticeIff_4 (l : ℂ) (L : PeriodPair) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (n : ℕ)
    (z : ℂ) : toAffinePoint_19 L l ((n : ℂ) * z) = n • toAffinePoint_19 L l z := by
  have := mulIdentity_259 l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem castIdentity_15 {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) h) (toAffinePoint_19 L m z) = toAffinePoint_19 L l z := by
  subst h
  rfl

theorem wIdentity_28 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) (w'' : ℂ) (hP : toAffinePoint_15 σ l P = toAffinePoint_19 L (σ l) w'') :
    toAffinePoint_26 σ l h P = toAffinePoint_19 L l w'' := by
  unfold toAffinePoint_26
  rw [hP]
  exact castIdentity_15 h L w''

theorem latticePos_3 (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem latticePos_2 (L : PeriodPair) (β : ℂ) (filterInProof_54 : β ≠ 0)
    (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hMulMemLattice_3 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hMulMemLattice_3 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.valueNeZero_183 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have hm2Impl : β * (β * w) ∈ L.lattice := hMulMemLattice_3 _ hw
    have := sub_mem hm1 hm2Impl
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases hn0Impl : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [hn0Impl] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e filterInProof_54
      · exact sub_eq_zero.mp e
    refine latticePos_3 L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply filterInProof_54
    rw [hb, h0]
    simp
  · exact latticePos_3 L w _ hn0Impl hn

def periodPair_19 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem periodPairIffLattice_2 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (periodPair_19 L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [periodPair_19]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [periodPair_19]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem arrIdentityIdentity_5 (l : ℂ) (L : PeriodPair) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) :
    L.g₂ = 4 * (IsogenyEstimates.arrIdentity l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (IsogenyEstimates.arrIdentity l ^ 3 / 27 - L.g₂ * IsogenyEstimates.arrIdentity l / 12) := by
  have e := IsogenyEstimates.TranscendenceMethod.U.weierstrassCurveIdentity L l h
  have e4 := congrArg WeierstrassCurve.a₄ e
  have e6 := congrArg WeierstrassCurve.a₆ e
  simp only [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, IsogenyEstimates.weierstrassCurveSubmodule] at e4 e6
  constructor
  · linear_combination (-4) * e4
  · linear_combination (-4) * e6

theorem arrIdentityMapDivEq (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := arrIdentityIdentity_5 l L h
  have ha : σ (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.arrIdentity l := by
    simp [IsogenyEstimates.arrIdentity, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem leAntisymmLogEq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.unfoldPeriodPairEq L L' h 4, IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.unfoldPeriodPairEq L L' h 6]
  exact ⟨rfl, rfl⟩

theorem latticeLatticePos (hG : PeriodPairLatticeCondition_8) : IntermediateFieldPeriodPairCondition := by
  intro F l β hl hLiftLeIdentity filterInProof_54 L hPolynomialIdentity_6 hMulMemLattice_3 w hw σ hF
  have hAddBound_26 : σ l = l := hF l hl
  have hRootDistinct : σ β = β := hF β hLiftLeIdentity
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, complexInProof_7⟩ := latticePos_2 L β filterInProof_54 hMulMemLattice_3 w hbw
  obtain ⟨L', hL'⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L w N hN complexInProof_7
  have hArrIdentityIdentity : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity (σ l)) = IsogenyEstimates.f (σ l) := by rw [hAddBound_26]; exact hPolynomialIdentity_6
  obtain ⟨-, hkerImpl, -⟩ := addIffLattice l L hPolynomialIdentity_6
  obtain ⟨-, hkerImpl_2, hMvPolynomialEqBy_5⟩ := addIffLattice (σ l) L hArrIdentityIdentity
  obtain ⟨w'', hw''⟩ := hMvPolynomialEqBy_5 (toAffinePoint_15 σ l (toAffinePoint_19 L l w))
  have hWEqBy_2 : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← hkerImpl_2, latticeIff_4 (σ l) L hArrIdentityIdentity N w'', hw'', ← map_nsmul, ← latticeIff_4 l L hPolynomialIdentity_6 N w,
      (hkerImpl _).2 complexInProof_7, map_zero]
  obtain ⟨L'', hInlEqBy_2⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L w'' N hN hWEqBy_2
  obtain ⟨e2, e3Impl⟩ := hG σ l L L hPolynomialIdentity_6 hArrIdentityIdentity w N hN complexInProof_7 L' hL' w'' hw'' L'' hInlEqBy_2
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero filterInProof_54
  have hLbImpl : L'.lattice = (periodPair_19 L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, periodPairIffLattice_2, inv_inv, ← hw z]
  obtain ⟨f2, f3Impl⟩ := leAntisymmLogEq L' _ hLbImpl
  obtain ⟨s2, s3Impl⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_21 L (periodPair_19 L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, t3Impl⟩ := arrIdentityMapDivEq σ l hAddBound_26 L hPolynomialIdentity_6
  have submoduleSpanInProof_52 : L''.lattice = L'.lattice := by
    refine JInvariantUnlikelyIntersections.J.weierstrassPInProof_4 L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, hRootDistinct, t2]
    · rw [e3Impl, f3Impl, s3Impl, map_mul, map_pow, map_inv₀, map_inv₀, hRootDistinct, t3Impl]
  have hWEqBy_4 : w'' ∈ L'.lattice := by
    rw [← submoduleSpanInProof_52]
    exact (hInlEqBy_2 w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 hWEqBy_4
  rw [wIdentity_28 σ l (hF l hl) L (toAffinePoint_19 L l w) w'' hw''.symm]
  obtain ⟨haddImpl, -, -⟩ := addIffLattice l L hPolynomialIdentity_6
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, haddImpl, mulIdentity_259 l L hPolynomialIdentity_6, (hkerImpl _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem wInProof (hG : PeriodPairLatticeCondition_8) : IntermediateFieldPeriodPairCondition := MaxSynthPendingDepthMemZmultiplesTheory.latticeLatticePos hG

end JInvariantUnlikelyIntersections.G
