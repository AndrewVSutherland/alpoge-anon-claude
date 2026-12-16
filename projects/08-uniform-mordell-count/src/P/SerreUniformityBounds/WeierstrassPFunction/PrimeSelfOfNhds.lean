module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.WeierstrassPFunction.TendstoCexp
public import P.SerreUniformityBounds.WeierstrassPFunction.Corollaries3
public import P.SerreUniformityBounds.WeierstrassPFunction.AIdentity
public import P.SerreUniformityBounds.WeierstrassPFunction.MulEqExp

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex

private lemma zModDistinct_14 (hA : WeierstrassCurvePeriodPairCondition_2) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : CorollariesCondition_2 W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (elimCexp_2 L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, hkerImpl, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (hkerImpl _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with mvPowerSeriesSlice
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - elimCexp_2 L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [mvPowerSeriesSlice, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [mvPowerSeriesSlice, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have h0Impl : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have h1Impl : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have e0Impl : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have e1' : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [elimCexp_2, h0Impl, h1Impl, e0Impl, e1', hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [mvPowerSeriesSlice] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [mvPowerSeriesSlice] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have hIntermediateFieldMembership : z ∈ L.lattice := by
      rw [hz]; exact (latticeIffZMod L hp.pos m n).2 ⟨hm, hn⟩
    have h0Impl : φ z = 0 := (hkerImpl z).2 hIntermediateFieldMembership
    rw [h0Impl, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := elimCexpNotMemLattice L hka
  have hLogLeZ_2 : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ hLogLeZ_2]
  congr 1
  have hper := L.weierstrassP_add_coe (elimCexp_2 L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma unfoldNegApplyEq {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    corollariesInProof_146 (-a) = corollariesInProof_146 a := by
  unfold corollariesInProof_146
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma modularFormNeZero_3 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma jInvIdentity_6 {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : ModularFormCondition W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : modularFormUpperHalfPlane τ = jInv W := by
  obtain ⟨hμ, h4, h6Impl⟩ := h
  have hD := modularFormNeZero_3 τ
  have hc := W.c_relation
  rw [h4, h6Impl] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold modularFormUpperHalfPlane jInv
  rw [hΔ, h4]
  field_simp

private lemma mulEqP_3 (p i : ℕ) : corollariesInProof_138 p i * corollariesInProof_129 p i = p := by
  unfold corollariesInProof_138 corollariesInProof_129
  split_ifs <;> ring

private lemma valuePos_218 {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < corollariesInProof_138 p i ∧ 0 < corollariesInProof_129 p i := by
  have := hp.pos
  unfold corollariesInProof_138 corollariesInProof_129
  split_ifs <;> constructor <;> omega

private lemma valuePos_292 {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (corollariesInProof_18 (corollariesInProof_138 p i) (corollariesInProof_149 p i) 0 (corollariesInProof_129 p i) z).im := by
  obtain ⟨hA, hD⟩ := valuePos_218 hp i
  have hA' : (0 : ℝ) < corollariesInProof_138 p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < corollariesInProof_129 p i := by exact_mod_cast hD
  have e : corollariesInProof_18 (corollariesInProof_138 p i) (corollariesInProof_149 p i) 0 (corollariesInProof_129 p i) z =
      ((corollariesInProof_138 p i : ℝ) / corollariesInProof_129 p i : ℝ) * z +
        ((corollariesInProof_149 p i : ℝ) / corollariesInProof_129 p i : ℝ) := by
    unfold corollariesInProof_18
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma addNeZero_37 {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have himImpl := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  rcases mul_eq_zero.1 himImpl with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma addIdentity_1212 (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    corollariesInProof_18 a b c d (corollariesInProof_18 a' b' 0 d' z) =
      corollariesInProof_18 (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold corollariesInProof_18
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma jInvIdentity_3 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv (weierstrassCurve_2 j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [jInv, weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma weierstrassCurveEqZero_4 (j₀ : ℤ) (t : ℂ) : (weierstrassCurve_2 j₀ t).b₂ = 0 := by
  unfold weierstrassCurve_2; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma zModNeZero_8 {p k : ℕ} (hk0Impl : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd hk0Impl h) (by omega)

private lemma zModNeZero_38 {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : CorollariesCondition_11 p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have hplImpl : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow hplImpl two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hplImpl two_ne_zero) hplImpl)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem primeSelfOfNhds : CorollariesCondition_437 := by
  intro hA hML indepInProof_39 hDV j₀ p S f a b l θ hj hp h5 hab hf hS weierstrassPInProof_12
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, valuationInProof_89, hABound_4, inlInProof_57, hmodImpl⟩ := analyticAtEqExp j₀ hj
  have hHballIdentity_2 : 0 < (τ 0).im := hmodImpl.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := hmodImpl.self_of_nhds.2.1
  have hPeriodPair : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := mulIdentity_726 h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := mulIdentity_726 (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose KInProof frInProof_2 using hPeriodPair
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (KInProof t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (KInProof t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [hmodImpl] with t ht using frInProof_2 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), CorollariesCondition_2 (weierstrassCurve_2 j₀ t) (KInProof t) := by
    filter_upwards [hmodImpl, hL] with t ht hl
    obtain ⟨hμt, h4, h6Impl⟩ := ht.2
    have hValuationEqLeMaxRight : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (KInProof t) hμt (by rw [hl.1, hValuationEqLeMaxRight]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, h6Impl]⟩
  have hdivImpl : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (KInProof t).weierstrassP (elimCexp_2 (KInProof t) p (k • a)) := by
    filter_upwards [hPL, hS] with t hplImpl hs
    obtain ⟨a, ha, hx⟩ := zModDistinct_14 hA _ _ hplImpl p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, weierstrassCurveEqZero_4]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := hdivImpl.self_of_nhds
  have hIcoEqLeRfl : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos hIcoEqLeRfl).continuousAt
  have hg0 : f 1 0 = (KInProof 0).weierstrassP (elimCexp_2 (KInProof 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos hIcoEqLeRfl]
    simpa using hx₀ 1 (by simp)
  have hconst := aIdentity_96 hDV KInProof valuationInProof_89.continuousAt hABound_4.continuousAt hHballIdentity_2 hμ0 hL hf1
    ha₀ hg0
  have hWeierstrassPIdentity : (KInProof 0).weierstrassP (elimCexp_2 (KInProof 0) p (l • a₀)) =
      corollariesInProof_9 j₀ θ ((KInProof 0).weierstrassP (elimCexp_2 (KInProof 0) p a₀)) := by
    have e1 := hx₀ l (zModNeZero_38 hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, weierstrassPInProof_12]
  obtain ⟨a', b', c', d', hdetImpl, hfix⟩ := mulEqExp_3 j₀ hj p a b l θ hab (KInProof 0)
    (by rw [hL.self_of_nhds.1, inlInProof_57]) hL.self_of_nhds.2 ha₀ hWeierstrassPIdentity
  set i := corollariesInProof_146 a₀ with hi
  set A := corollariesInProof_138 p i
  set B := corollariesInProof_149 p i
  set D := corollariesInProof_129 p i
  have hDne : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (valuePos_218 hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hdetImpl
    simp at hdetImpl
  have hden : ∀ z : ℂ, 0 < (corollariesInProof_18 A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := addNeZero_37 hcd hz
    simpa [corollariesInProof_18] using this
  have hAD := mulEqP_3 p i
  have hValuePosIdentity_10 : 0 < (corollariesInProof_18 A B 0 D (τ 0)).im := valuePos_292 hp i hHballIdentity_2
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, hHballIdentity_2, ?_,
    valuationInProof_89.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [inlInProof_57, expInProof_69]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * hdetImpl + hAD
  · rw [jInvIdentity_6 hmodImpl.self_of_nhds.2, jInvIdentity_3 j₀ hj]
  · rw [← addIdentity_1212 _ _ _ _ _ _ _ hDne (hden _ hValuePosIdentity_10), inlInProof_57, hfix]
  · filter_upwards [hmodImpl, hL, hdivImpl, hS, hconst] with t hm hl hd hs hc
    obtain ⟨tMembership, hat, hxt⟩ := hd
    have hg : f 1 t = (KInProof t).weierstrassP (elimCexp_2 (KInProof t) p tMembership) := by
      rw [← hs.2 1 one_pos hIcoEqLeRfl]
      simpa using hxt 1 (by simp)
    have hLogBound_36 : corollariesInProof_146 tMembership = i := by
      rcases hc tMembership hat hg with h | h
      · rw [h]
      · rw [h, unfoldNegApplyEq]
    have hq := icoXRepIdentity hML indepInProof_39 (weierstrassCurve_2 j₀ t) p h5 (weierstrassCurveEqZero_4 j₀ t) hm.1 hm.2
      (KInProof t) hl.1 hl.2 tMembership hat (S t) fun k hk ↦ by
        rw [hxt k (zModNeZero_8 (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), weierstrassCurveEqZero_4]
        ring
    rw [hLogBound_36] at hq
    refine ⟨jInvIdentity_6 hm.2, ?_⟩
    have himt := valuePos_292 hp i hm.1
    rw [← addIdentity_1212 _ _ _ _ _ _ _ hDne (hden _ himt), matrixDetFinTwoOfEq hdetImpl himt,
      hq]

end Corollaries
