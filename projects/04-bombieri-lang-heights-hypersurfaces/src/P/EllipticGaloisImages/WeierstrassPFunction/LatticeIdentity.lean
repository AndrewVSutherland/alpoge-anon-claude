module
public import P.EllipticGaloisImages.WeierstrassPFunction.UnionIdentity
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeIdentity2
public import P.EllipticGaloisImages.WeierstrassPFunction.ZNotMemLattice
public import P.EllipticGaloisImages.WeierstrassPFunction.WeierstrassPIdentity2
public import P.EllipticGaloisImages.WeierstrassPFunction.VAddEqZero
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PowNeZeroMulNeZero
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeToAddSubgroup

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma mIdentity_28 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at himImpl
  have hn : n = 0 := by
    rcases himImpl with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma imageInProof_15 {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : LatticeCondition L Λ s) :
    LatticeCondition L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma elimCexpMemLattice_2 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * elimCexp p a τ ∈ (periodPair_3 τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * elimCexp p a τ = (a 0).val - (a 1).val * τ := by
    rw [elimCexp]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [periodPair_3]
  push_cast
  ring

private lemma aEqB_120 {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : elimCexp p a τ - elimCexp p b τ ∈ (periodPair_3 τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [periodPair_3, elimCexp] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := mIdentity_28 h0
  have hvalImpl : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact hvalImpl _ _ m h₀
  · exact (hvalImpl _ _ n h₁).symm

private lemma elimCexpNotMemLattice_3 {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : LatticeCondition (periodPair_3 τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : elimCexp p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := latticeToAddSubgroup _ _ s hs _ h
  have h₂ := elimCexpMemLattice_2 τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : elimCexp p a τ ∈ (periodPair_3 τ).lattice := by
    have e : elimCexp p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * elimCexp p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * elimCexp p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination elimCexp p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine aEqB_120 (τ := τ) (b := 0) ?_
  simpa [elimCexp] using hx

section PlaceImpl

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma valuationLeOne_36 (fIdentity : VAddCondition ι w K hK v) {x : L}
    (hx : 0 ≤ vAdd w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [fIdentity x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma oneStrictBound_116 (fIdentity : VAddCondition ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [fIdentity x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold vAdd
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma valuationIdentity_21 (fIdentity : VAddCondition ι w K hK v) {n : ℕ} (hn0Impl : n ≠ 0)
    (hn : vAdd w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, fIdentity _ (Nat.cast_ne_zero.2 hn0Impl), hn, neg_zero, zpow_zero]

end PlaceImpl

theorem latticeIdentity_4 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = modularFormDiscriminant τ) (hValuationLeOne_2 : 0 ≤ vAdd w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : LatticeCondition (periodPair_3 τ) Λ₁ s₁) (hs₂ : LatticeCondition (periodPair_3 τ) Λ₂ s₂)
    (hw : vAdd w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (coprimeCard : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (latticeInProof_19 : ∀ k v, ι (ξ 0 k v) = weierstrassPInProof_3 k Λ₁ (elimCexp p v τ))
    (latticeInProof_20 : ∀ k v, ι (ξ 1 k v) = weierstrassPInProof_3 k Λ₂ (elimCexp p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : periodPair_5 τ = corollariesInProof_11 (periodPair_3 τ) := by
    simp only [periodPair_5, periodPair_6, periodPair_8, corollariesInProof_11]
    ring
  have hD0 : corollariesInProof_11 (periodPair_3 τ) ≠ 0 := hD ▸ periodPairNeZero τ
  obtain ⟨c, hMaxEqLeMaxRight_4⟩ :=
    IsAlgClosed.exists_pow_nat_eq (corollariesInProof_11 (periodPair_3 τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using hMaxEqLeMaxRight_4.symm)
  obtain ⟨M, hM, hCardEqBy_62, hSumInvPow, -⟩ := latticeEqWeierstrassP (periodPair_3 τ) hc
  obtain ⟨hLe_157, cardInProof_133, -, -, -⟩ := latticeEqWeierstrassP Λ₁ hc
  obtain ⟨hLattice_12, cardInProof_135, -, -, -⟩ := latticeEqWeierstrassP Λ₂ hc
  have hSummableIdentity_3 := imageInProof_15 hc hM cardInProof_133 hs₁
  have hToAffineEqBy := imageInProof_15 hc hM cardInProof_135 hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : corollariesInProof_11 M = 1 := by
    have e : corollariesInProof_11 M = c ^ 12 * corollariesInProof_11 (periodPair_3 τ) := by
      simp only [corollariesInProof_11, hCardEqBy_62, hSumInvPow]
      ring
    rw [e, hMaxEqLeMaxRight_4, inv_mul_cancel₀ hD0]
  have hJImpl : periodPair_7 τ = ι j := by rw [hj]; exact powNeZeroMulNeZero τ
  have hPowIdentity_452 : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← hJImpl, periodPair_7, hD, periodPair_6, hCardEqBy_62]
    have e : (c ^ 4 * (periodPair_3 τ).g₂) ^ 3 = c ^ 12 * (periodPair_3 τ).g₂ ^ 3 := by ring
    rw [e, hMaxEqLeMaxRight_4]
    field_simp
    ring
  have hPowEqSub_2 : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [corollariesInProof_11] at h
    linear_combination (-1728) * h + hPowIdentity_452
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have hIsAlgebraicEqBy_29 : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← hPowIdentity_452]
      field_simp
    rw [e]
    exact halg _
  have hIsAlgebraicEqBy_28 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← hPowEqSub_2]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, hMulEqUnits⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hMulEqUnits]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, fIdentity, hFIdentity_6, hFIdentity_5, hAevalGt_2⟩ := zNotMemLattice_2 ι w M hIsAlgebraicEqBy_29 hIsAlgebraicEqBy_28 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      vAdd w (x : L) = 0 := by
    intro x y hxy hy
    refine vAddEqZero_8 hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have hv2Impl : v 2 = 1 := by
    have h := valuationIdentity_21 fIdentity (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [hMulEqUnits]; ring) (by omega))
    simpa using h
  have hOneIdentity_14 : v 3 = 1 := by
    have h := valuationIdentity_21 fIdentity (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [hMulEqUnits]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    valuationIdentity_21 fIdentity hm0.ne' (hw' m 6 (by rw [hMulEqUnits]; ring) (by norm_num))
  have hValuationIdentity_17 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, hv2Impl, hOneIdentity_14]
    norm_num
  have hLattice_4 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, hOneIdentity_14]
    norm_num
  have hIdealEqBy_2 : v ⟨ι j, hK j⟩ ≤ 1 := valuationLeOne_36 fIdentity hValuationLeOne_2
  have hv₂ : v ⟨M.g₂, hFIdentity_6⟩ ≤ 1 := by
    have e : (⟨M.g₂, hFIdentity_6⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact hPowIdentity_452)
    have h := congrArg v e
    rw [map_mul, map_pow, hValuationIdentity_17, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hIdealEqBy_2)
  have hOneBound_7 : v ⟨M.g₃, hFIdentity_5⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, hFIdentity_5⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact hPowEqSub_2)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, hValuationIdentity_17, hLattice_4, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le hIdealEqBy_2 hValuationIdentity_17.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * elimCexp p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = elimCexp p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact aEqB_120 h
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have hZmem : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [hZImpl] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have hCardEqPow_2 : Z.card = p ^ 2 - 1 := by
    rw [hZImpl, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have complexInProof_15 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := hZmem z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * elimCexp p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * elimCexp p a τ) := by
      rw [hMulEqUnits]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (elimCexpMemLattice_2 τ a) _
  have hZIdentity : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := hZmem z hz
    obtain ⟨b, -, rfl⟩ := hZmem z' hz'
    rw [hfinj a b h]
  have dependsOnInProof_15 : ∀ z ∈ Z, z ∉ hLe_157.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hZmem z hz
    rw [cardInProof_133, hcf]
    exact elimCexpNotMemLattice_3 hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) coprimeCard) ha
  have hZNotMemLattice : ∀ z ∈ Z, z ∉ hLattice_12.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hZmem z hz
    rw [cardInProof_135, hcf]
    exact elimCexpNotMemLattice_3 hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) coprimeCard) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [hCardEqPow_2, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have hValuation_6 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : weierstrassPInProof_3 k hLe_157 z ∈ K)
      (h₂ : weierstrassPInProof_3 k hLattice_12 z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := hZmem z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show weierstrassPInProof_3 k hLe_157 (f a) - weierstrassPInProof_3 k hLattice_12 (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [weierstrassPIdentity_6 k hc cardInProof_133, weierstrassPIdentity_6 k hc cardInProof_135, hcf, ← latticeInProof_19, ← latticeInProof_20, map_sub]
    rw [e]
    exact oneStrictBound_116 fIdentity (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, hAddLePmin, hidImpl, ha, hcd, valuationWithZero_4⟩ :=
    unionIdentity_18 M K v hv2Impl hOneIdentity_14 hFIdentity_6 hFIdentity_5 hv₂ hOneBound_7 hΔ hm0 hvm hAevalGt_2 hSummableIdentity_3 hToAffineEqBy
      (by rw [hcard, hMulEqUnits]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, hMulEqUnits]; exact ⟨p * (s₁.card + 1), by ring⟩) Z complexInProof_15 dependsOnInProof_15 hZNotMemLattice hZIdentity hZc hValuation_6
  have heq := latticeIdentity_6 hSummableIdentity_3 hToAffineEqBy he hl hAddLePmin hidImpl ha hcd valuationWithZero_4
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ hLe_157.lattice := fun z ↦ by
    rw [cardInProof_133, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ hLattice_12.lattice := fun z ↦ by
    rw [cardInProof_135, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end Corollaries.LargeModPImage
