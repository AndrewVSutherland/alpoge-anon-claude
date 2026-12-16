module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.WeierstrassPFunction.IcoXRepEqPow
public import P.SerreUniformityBounds.WeierstrassPFunction.OfComplexModularForm
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex

def corollariesInProof_138 (p i : ℕ) : ℤ := if i < p then 1 else p

def corollariesInProof_149 (p i : ℕ) : ℤ := if i < p then i else 0

def corollariesInProof_129 (p i : ℕ) : ℤ := if i < p then p else 1

def corollariesInProof_146 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : ℕ :=
  if a 0 = 0 then p else (a 1 / a 0).val

private noncomputable def periodPair_30 (τ : UpperHalfPlane) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := 2 * (Real.pi : ℂ) / μ * τ
  ω₂ := 2 * (Real.pi : ℂ) / μ
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have hc : 2 * (Real.pi : ℂ) / μ ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero two_ne_zero this) hμ
    have h0 : (s : ℂ) * τ + t = 0 := by
      have : 2 * (Real.pi : ℂ) / μ * ((s : ℂ) * τ + t) = 0 := by
        rw [← hst]; simp only [Complex.real_smul]; ring
      exact (mul_eq_zero.mp this).resolve_left hc
    have himImpl := congrArg Complex.im h0
    have hreImpl := congrArg Complex.re h0
    simp at himImpl hreImpl
    have hs : s = 0 := by
      rcases himImpl with h | h
      · exact h
      · exact absurd h τ.im_pos.ne'
    subst hs
    simp at hreImpl
    exact ⟨rfl, hreImpl⟩

theorem mulIdentity_726 {τ μ : ℂ} (hτ : 0 < τ.im) (hμ : μ ≠ 0) :
    ∃ L : PeriodPair, L.ω₁ = 2 * Real.pi / μ * τ ∧ L.ω₂ = 2 * Real.pi / μ :=
  ⟨periodPair_30 ⟨τ, hτ⟩ μ hμ, rfl, rfl⟩

private lemma modularFormIdentity_14 {W : WeierstrassCurve ℂ} {τ : UpperHalfPlane} {μ : ℂ}
    (hM : ModularFormCondition W.c₄ W.c₆ τ μ) : W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
  have h := W.c_relation
  rw [hM.2.1, hM.2.2] at h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  linear_combination h / 1728

private lemma icoXRepIdentity_5 (hML : PeriodPairModularFormCondition) {W : WeierstrassCurve ℂ}
    (hb : W.b₂ = 0) {τ τ' : UpperHalfPlane} {μ μ' : ℂ} (hM : ModularFormCondition W.c₄ W.c₆ τ μ)
    (hμ' : μ' ≠ 0) (L L' : PeriodPair) (hL₁ : L.ω₁ = 2 * (Real.pi : ℂ) / μ * τ)
    (hL₂ : L.ω₂ = 2 * (Real.pi : ℂ) / μ) (hMulIdentity_444 : L'.ω₁ = 2 * (Real.pi : ℂ) / μ' * τ')
    (hMulIdentity_154 : L'.ω₂ = 2 * (Real.pi : ℂ) / μ') {p : ℕ} (P : W.toAffine.Point) (X : ℕ → ℂ)
    (hX : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = X k)
    (hg : L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12))
    (hr : icoTwoCubic W p P =
      μ ^ 12 * ModularForm.discriminant τ / (μ' ^ 12 * ModularForm.discriminant τ')) :
    icoXRep W p P = modularFormUpperHalfPlane τ' := by
  have hμ := hM.1
  have hg₂ : L.g₂ = W.c₄ / 12 := by
    rw [(hML τ μ L hμ hL₁ hL₂).1, hM.2.1]
  have hPeriodPairIdentity_3 : L'.g₂ = μ' ^ 4 * ModularForm.E₄ τ' / 12 := (hML τ' μ' L' hμ' hMulIdentity_444 hMulIdentity_154).1
  have hNormLtOne : W.b₄ = -W.c₄ / 24 := by
    have : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [this, hb]; ring
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      6 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hX k hk, hb, hNormLtOne, hg₂]; ring
  have hc : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      μ' ^ 4 * ModularForm.E₄ τ' := by
    rw [hsum]
    have relIndexInProof_2 : 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) =
        μ' ^ 4 * ModularForm.E₄ τ' / 12 - W.c₄ / 12 := by
      rw [← hPeriodPairIdentity_3, hg, hg₂]; ring
    linear_combination 12 * relIndexInProof_2
  have hd := ModularForm.discriminant_ne_zero τ
  have hd' := ModularForm.discriminant_ne_zero τ'
  have hModularFormIdentity := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ'
  have hτ' : UpperHalfPlane.ofComplex (τ' : ℂ) = τ' := UpperHalfPlane.ofComplex_apply τ'
  unfold icoXRep
  rw [hc, hr, modularFormIdentity_14 hM, modularFormUpperHalfPlane, hτ']
  have hE : ModularForm.E₄ τ' ^ 3 - ModularForm.E₆ τ' ^ 2 ≠ 0 := by
    intro h; apply hd'; rw [hModularFormIdentity, h]; simp
  rw [hModularFormIdentity]
  field_simp

private lemma xDivisibility_6 {p : ℕ} {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h

private lemma elimCexpMemLattice_5 {L : PeriodPair} {p : ℕ} [NeZero p]
    (a : Fin 2 → ZMod p) (k : ℕ) :
    (k : ℂ) * elimCexp_2 L p a - elimCexp_2 L p (k • a) ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨c₀, hc₀⟩ := xDivisibility_6 (p := p)
    (x := (k * (a 0).val : ℤ) - ((k • a) 0).val) (by push_cast; simp)
  obtain ⟨c₁, hc₁⟩ := xDivisibility_6 (p := p)
    (x := (k * (a 1).val : ℤ) - ((k • a) 1).val) (by push_cast; simp)
  refine PeriodPair.mem_lattice.mpr ⟨c₀, c₁, ?_⟩
  have e₀ : ((k : ℂ) * (a 0).val - ((k • a) 0).val) = p * c₀ := by exact_mod_cast hc₀
  have e₁ : ((k : ℂ) * (a 1).val - ((k • a) 1).val) = p * c₁ := by exact_mod_cast hc₁
  simp only [elimCexp_2]
  field_simp
  linear_combination (-L.ω₁) * e₀ - L.ω₂ * e₁

private lemma elimCexpNotMemLattice {L : PeriodPair} {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : elimCexp_2 L p a ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [elimCexp_2] at hmn
  have key : (((a 0).val : ℝ) - p * m) • L.ω₁ + (((a 1).val : ℝ) - p * n) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    field_simp at hmn
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.mp L.indep _ _ key
  have hvImpl : ∀ (x : ZMod p) (m : ℤ), (x.val : ℝ) - p * m = 0 → x = 0 := by
    intro x m hx
    have hz : (x.val : ℤ) = p * m := by exact_mod_cast sub_eq_zero.mp hx
    have hdvd : p ∣ x.val := Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
  refine ha (funext fun i ↦ ?_)
  fin_cases i
  · simpa using hvImpl _ _ h₀
  · simpa using hvImpl _ _ h₁

private lemma latticeIffElimCexp {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 = 0) (ha : a ≠ 0) (h₁ : L'.ω₁ = L.ω₁) (h₂ : L'.ω₂ = L.ω₂ / p)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * elimCexp_2 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : a 1 ≠ 0 := by
    intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨c, hc⟩ := xDivisibility_6 (p := p)
    (x := (((a 1)⁻¹).val * (a 1).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h1])
  have polynomialEqMvPolynomial : (((a 1)⁻¹).val : ℂ) * (a 1).val - 1 = p * c := by exact_mod_cast hc
  have hz : elimCexp_2 L p a = (a 1).val * L.ω₂ / p := by
    simp [elimCexp_2, h0]
  rw [hz]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨B * ((a 1)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨A, -B * c, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination (norm := skip) (B * L.ω₂ / p) * polynomialEqMvPolynomial
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨C, k * (a 1).val + D * p, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) hCD
    field_simp
    ring

private lemma latticeIffElimCexp_2 {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 ≠ 0)
    (h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p) (h₂ : L'.ω₂ = L.ω₂)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * elimCexp_2 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨c₁, hc₁⟩ := xDivisibility_6 (p := p)
    (x := (((a 0)⁻¹).val * (a 0).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h0])
  obtain ⟨c₂, hc₂⟩ := xDivisibility_6 (p := p)
    (x := ((a 1 / a 0).val * (a 0).val : ℤ) - (a 1).val) (by push_cast; simp [div_mul_cancel₀ _ h0])
  obtain ⟨c₃, hc₃⟩ := xDivisibility_6 (p := p)
    (x := ((a 1 / a 0).val : ℤ) - (a 1).val * ((a 0)⁻¹).val) (by push_cast; simp [div_eq_mul_inv])
  have e₁ : (((a 0)⁻¹).val : ℂ) * (a 0).val - 1 = p * c₁ := by exact_mod_cast hc₁
  have e₂ : (((a 1 / a 0).val : ℂ)) * (a 0).val - (a 1).val = p * c₂ := by exact_mod_cast hc₂
  have e₃ : (((a 1 / a 0).val : ℂ)) - (a 1).val * ((a 0)⁻¹).val = p * c₃ := by exact_mod_cast hc₃
  simp only [elimCexp_2]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨A * ((a 0)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨-A * c₁, A * c₃ + B, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) (A * L.ω₁ / p) * e₁ - (A * L.ω₂ / p) * e₃
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr
      ⟨k * (a 0).val + C * p, -k * c₂ - C * (a 1 / a 0).val + D, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linear_combination (norm := skip) hCD + (k * L.ω₂ / p) * e₂
    field_simp
    ring

theorem icoXRepIdentity (hML : PeriodPairModularFormCondition) (indepInProof_39 : WeierstrassCurvePrimeCondition_4)
    (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    (hb : W.b₂ = 0) {τ μ : ℂ} (hτ : 0 < τ.im)
    (hM : ModularFormCondition W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) (L : PeriodPair)
    (hL₁ : L.ω₁ = 2 * Real.pi / μ * τ) (hL₂ : L.ω₂ = 2 * Real.pi / μ) (a : Fin 2 → ZMod p)
    (ha : a ≠ 0) (P : W.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (elimCexp_2 L p (k • a)) - W.b₂ / 12) :
    modularFormUpperHalfPlane (corollariesInProof_18 (corollariesInProof_138 p (corollariesInProof_146 a)) (corollariesInProof_149 p (corollariesInProof_146 a)) 0
      (corollariesInProof_129 p (corollariesInProof_146 a)) τ) = icoXRep W p P := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hLogCard_2 : (UpperHalfPlane.ofComplex τ : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have hUpperHalfPlaneIdentity : L.ω₁ = 2 * (Real.pi : ℂ) / μ * (UpperHalfPlane.ofComplex τ) := by rw [hLogCard_2]; exact hL₁
  have hμ := hM.1
  have hz : elimCexp_2 L p a ∉ L.lattice := elimCexpNotMemLattice ha
  have hpz : (p : ℂ) * elimCexp_2 L p a ∈ L.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨(a 0).val, (a 1).val, ?_⟩
    simp only [elimCexp_2, Int.cast_natCast]
    field_simp
  have hX : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (k * elimCexp_2 L p a) := by
    intro k hk
    rw [hx k hk, hb, zero_div, sub_zero]
    have h := L.weierstrassP_add_coe (elimCexp_2 L p (k • a))
      ⟨_, elimCexpMemLattice_5 (L := L) a k⟩
    simp only at h
    rw [← h]
    congr 1
    ring
  have hr : icoTwoCubic W p P = matrixModularForm (UpperHalfPlane.ofComplex τ) a := by
    rw [← indepInProof_39 W p (UpperHalfPlane.ofComplex τ) μ L a
      (fun k ↦ L.weierstrassP (elimCexp_2 L p (k • a)) - W.b₂ / 12) (by omega) hM hUpperHalfPlaneIdentity hL₂ ha
      (fun k _ ↦ rfl)]
    unfold icoTwoCubic
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by rw [hx k hk]
  by_cases h0 : a 0 = 0
  · have hi : corollariesInProof_146 a = p := by simp [corollariesInProof_146, h0]
    rw [hi]
    simp only [corollariesInProof_138, corollariesInProof_149,   corollariesInProof_129, lt_irrefl, ite_false]
    have hw : corollariesInProof_18 p 0 0 1 τ = p * τ := by simp [corollariesInProof_18]
    have hUpperHalfPlaneDistinct : 0 < (corollariesInProof_18 p 0 0 1 τ).im := by
      rw [hw]; simpa using mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hτ
    have hτ' : (UpperHalfPlane.ofComplex (corollariesInProof_18 p 0 0 1 τ) : ℂ) = p * τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hUpperHalfPlaneDistinct]; exact hw
    have hμ' : (p : ℂ) * μ ≠ 0 := mul_ne_zero hp0 hμ
    set τ' := UpperHalfPlane.ofComplex (corollariesInProof_18 p 0 0 1 τ)
    set L' := periodPair_30 τ' (p * μ)   hμ'
    have h₁ : L'.ω₁ = L.ω₁ := by
      simp only [L', periodPair_30, hτ', hL₁]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ / p := by
      simp only [L', periodPair_30, hL₂]; field_simp
    have hg := icoIdentity_9 L L' p hp   _ hz hpz (latticeIffElimCexp h0 ha h₁ h₂)
    have hscImpl : castPosOut_3 p • UpperHalfPlane.ofComplex τ = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, hτ', hLogCard_2]
      simp [castPosOut_3, Complex.real_smul]
    have key := icoXRepIdentity_5            hML hb (τ' := τ') hM hμ' L L' hUpperHalfPlaneIdentity hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * elimCexp_2 L p a)) hX hg (by
        rw [hr]
        simp only [matrixModularForm, h0, ite_true, hscImpl]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]
  · have hbl : (a 1 / a 0).val < p := ZMod.val_lt _
    have hi : corollariesInProof_146 a = (a 1 / a 0).val := by simp [corollariesInProof_146, h0]
    rw [hi]
    simp only [corollariesInProof_138, corollariesInProof_149, corollariesInProof_129, hbl, ite_true]
    have hw : corollariesInProof_18 1 ((a 1 / a 0).val : ℕ) 0 p τ = (τ + (a 1 / a 0).val) / p := by
      simp [corollariesInProof_18]
    have hUpperHalfPlaneDistinct : 0 < (corollariesInProof_18 1 ((a 1 / a 0).val : ℕ) 0 p τ).im := by
      rw [hw, Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos hτ (by exact_mod_cast hp.pos)
    have hτ' : (UpperHalfPlane.ofComplex (corollariesInProof_18 1 ((a 1 / a 0).val : ℕ) 0 p τ) : ℂ) =
        (τ + (a 1 / a 0).val) / p := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hUpperHalfPlaneDistinct]; exact hw
    set τ' := UpperHalfPlane.ofComplex (corollariesInProof_18 1 ((a 1 / a 0).val : ℕ) 0 p τ)
    set L' := periodPair_30 τ' μ hμ
    have h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p := by
      simp only [L', periodPair_30, hτ', hL₁, hL₂]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ := by simp only [L', periodPair_30, hL₂]
    have hg := icoIdentity_9 L L' p hp _ hz hpz (latticeIffElimCexp_2 h0 h₁ h₂)
    have hscImpl : invPosCastPos p • (((a 1 / a 0).val : ℝ) +ᵥ UpperHalfPlane.ofComplex τ) = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, hτ', hLogCard_2]
      simp only [invPosCastPos, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp
      ring
    have key := icoXRepIdentity_5 hML hb (τ' := τ') hM hμ L L' hUpperHalfPlaneIdentity hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * elimCexp_2 L p a)) hX hg (by
        rw [hr]
        simp only [matrixModularForm, h0, ite_false, hscImpl]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]

end Corollaries
