import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.IdealCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

noncomputable section

open IsogenyEstimates.TranscendenceMethod.U in
theorem mulMemLattice_9 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem mIdentity_13 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem periodPairMemLatticeDvd (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := mIdentity_13 L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem posMemLattice (L M : PeriodPair) (v : ℂ) (hM : JInvariantUnlikelyIntersections.G.LatticeCondition_3 L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (periodPairMemLatticeDvd L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with hgdef
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set b0Impl := b / g
  have hz := L.lattice.sub_mem (mulMemLattice_9 L b0Impl ha) (mulMemLattice_9 L a0 hb)
  have hz' : ((b0Impl : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (b0Impl : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((b0Impl : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := periodPairMemLatticeDvd L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem castIdentity_15 (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) h) (JInvariantUnlikelyIntersections.G.toAffinePoint_19 L m z) =
      JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l z := by
  subst h; rfl

theorem mulIdentity_259 (l : ℂ) (L : PeriodPair) (hPolynomialIdentity_6 : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (k : ℤ)
    (z : ℂ) : JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l ((k : ℂ) * z) = k • JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l z := by
  obtain ⟨haddImpl, -, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hPolynomialIdentity_6
  have := map_zsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L haddImpl) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem natAbsEqOne_2 (L M : PeriodPair) (v : ℂ) (hM : JInvariantUnlikelyIntersections.G.LatticeCondition_3 L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra hNeInProof
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime hNeInProof
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine posMemLattice L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hk0Impl : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact mulMemLattice_9 M _ (hsub z hz)

theorem stabInProof_19 (wInProof_3 : JInvariantUnlikelyIntersections.G.PeriodPairLatticeCondition_8) : JInvariantUnlikelyIntersections.G.IntermediateFieldPeriodPairCondition_2 := by
  intro F l hl L hPolynomialIdentity_6 hLattice_2 w N hN complexInProof_7 L' hL' hRangeNeSubtype σ hF
  have hs : σ l = l := hF l hl
  have hLIdentityIdentity : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity (σ l)) = IsogenyEstimates.f (σ l) := by rw [hs]; exact hPolynomialIdentity_6
  obtain ⟨-, hkerImpl, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hPolynomialIdentity_6
  obtain ⟨-, hWInProof_8, hWInProof_13⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice (σ l) L hLIdentityIdentity
  set P := JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l w with hPdef
  obtain ⟨w'', hw''⟩ : ∃ w'', JInvariantUnlikelyIntersections.G.toAffinePoint_19 L (σ l) w'' = JInvariantUnlikelyIntersections.G.toAffinePoint_15 σ l P := hWInProof_13 _
  have wittVector_115 : (N : ℤ) • P = 0 := by
    rw [hPdef, ← mulIdentity_259 l L hPolynomialIdentity_6]
    exact (hkerImpl _).2 (by exact_mod_cast complexInProof_7)
  have hWEqBy_2 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := mulIdentity_259 (σ l) L hLIdentityIdentity N w''
    rw [hw'', ← map_zsmul, wittVector_115, map_zero] at e
    exact_mod_cast (hWInProof_8 _).1 e
  obtain ⟨L'', hInlEqBy_2⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L w'' N hN hWEqBy_2
  obtain ⟨hg2, hg3⟩ := wInProof_3 σ l L L hPolynomialIdentity_6 hLIdentityIdentity w N hN complexInProof_7 L' hL' w'' hw'' L'' hInlEqBy_2
  have hj : JInvariantUnlikelyIntersections.P.germInProof L'' = JInvariantUnlikelyIntersections.P.germInProof L' := by
    have : JInvariantUnlikelyIntersections.P.germInProof L'' = σ (JInvariantUnlikelyIntersections.P.germInProof L') := by
      unfold JInvariantUnlikelyIntersections.P.germInProof; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ hRangeNeSubtype]
  obtain ⟨s, hs0, hsL⟩ := JInvariantUnlikelyIntersections.J.periodPair_13.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have hCardinalIdentity_2 : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have hLIdentity_3 : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (hInlEqBy_2 z).2 ⟨0, by simpa using hz⟩
  have hLatticeEqBy_11 : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (hInlEqBy_2 z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (mulMemLattice_9 L _ hk) (mulMemLattice_9 L _ hWEqBy_2)
  obtain ⟨n, hn⟩ := hLattice_2 ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact hLatticeEqBy_11 _ ((hmem _).2 ⟨z, hCardinalIdentity_2 z hz, rfl⟩))
  have inlInr : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn0Impl : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left inlInr)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl hn0Impl)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hgzImpl : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgzImpl
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact hn0Impl hga
  have hb0Impl : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have hIdealEqHa : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hAlgebraMapNeMapNeZero : (b : ℂ) ≠ 0 := by exact_mod_cast hb0Impl
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have e3Impl := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff hAlgebraMapNeMapNeZero]
    linear_combination e3Impl
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine natAbsEqOne_2 L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', hzzImpl⟩ := (hmem z).1 (hLIdentity_3 z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← hzzImpl, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (mulMemLattice_9 L' u (hCardinalIdentity_2 z hz)) (mulMemLattice_9 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine natAbsEqOne_2 L L'' w'' hInlEqBy_2 b hb0Impl fun z hz => ?_
    have heightLeFinrank : s * z ∈ L''.lattice := (hmem _).2 ⟨z, hCardinalIdentity_2 z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (mulMemLattice_9 L'' v (hLIdentity_3 z hz)) (mulMemLattice_9 L'' u heightLeFinrank)
  have hWIdentity_5 : w'' ∈ L''.lattice := (hInlEqBy_2 w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', hzzImpl⟩ := (hmem _).1 hWIdentity_5
  have hWEqBy_5 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← hzzImpl, h, one_mul]; exact hz'
    · rw [← hzzImpl, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 hWEqBy_5
  have hfix : JInvariantUnlikelyIntersections.G.toAffinePoint_26 σ l hs P = JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l w'' := by
    show cast _ (JInvariantUnlikelyIntersections.G.toAffinePoint_15 σ l P) = _
    rw [← hw'']
    exact castIdentity_15 L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨haddImpl, -, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hPolynomialIdentity_6
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) ((k : ℂ) * w + (w'' - k * w))
  rw [haddImpl, (hkerImpl _).2 hk, add_zero]
  exact (mulIdentity_259 l L hPolynomialIdentity_6 k w).symm

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

namespace JInvariantUnlikelyIntersections.G

theorem stabInProof_28 (h : submonoidInProof) : IntermediateFieldPeriodPairCondition_2 := MaxSynthPendingDepthMapTheory.stabInProof_19 h.1

end JInvariantUnlikelyIntersections.G
