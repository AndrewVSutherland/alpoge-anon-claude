import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.ThetaCharacteristics.DerivationMvPolynomial
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentityIdentity

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem powEqMul_112 (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem mulIdentity_1052 {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, powEqMul_112] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem existsCastNeZeroNeZero (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, powEqMul_112]
  congr 1
  push_cast
  ring

theorem kEqAdd {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := rEqK (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (SpanBoundArithmeticActionCondition.valueNeZero (1 / n)) (by
    rw [← SpanBoundArithmeticActionCondition.addEqMul, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem intermediateFieldIdentity_65 (z : r ≠ 0) (s : subringMvPolynomial Ω) (s' : subringMvPolynomial Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : toLexInProof (Fin g) r, intermediateFieldInProof Ω' (existsEncArr (natDegreeEqEval b)) = c' * σ (intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))) / c))
    {a : ZmultiplesCarrier (Fin g)} (ha : r • a ∈ submoduleInProof_19 _) : intermediateFieldInProof Ω' (existsEncArr a) = c' * σ (intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k a)) / c) := by
  obtain ⟨b, hb⟩ := subMembership_27 z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = natDegreeEqEval b + l := ⟨a - natDegreeEqEval b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (intermediateFieldGt_2 s one_ne_zero).mapsToIdentity (derivationMvPolynomial k (natDegreeEqEval b)) _ (addMemSubAddCancelMem k hb)
  have p' := (intermediateFieldGt_2 s' one_ne_zero).mapsToIdentity (natDegreeEqEval b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := mulEqS_2 (n := r) (castNeZeroFieldSimpMem_2 z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := PadicAlgClRingAutTheory.existsDotProduct hb hb
  have := mulIdentity_1052 (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + subIsSymm (natDegreeEqEval b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, mulIdentity_540, show (derivationMvPolynomial k l).1 ⬝ᵥ (derivationMvPolynomial k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [derivationMvPolynomial], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem nNeIntermediateField (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : toLexInProof (Fin g) r → ℂ, polynomialInProof_3 (y · ≠ 0) →
      MvPolynomialTotalDegreeCondition_2 ζ (D (g + r)) ⊤ y → MatrixIntermediateFieldCondition_6 e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), subringMvPolynomial Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : toLexInProof (Fin g) (R g), σ (intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c) = intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, ComplexTori.SubmoduleCondition_5 (fun t : ℚ => ex t) (fun a => intermediateFieldInProof Ω (existsEncArr a) / c) σ N U ∧
        ∀ l ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g), ∃ l' ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := submoduleInProof_12.H.inlIdentityIdentity
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have intermediateFieldFrame : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨intermediateFieldFrame, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N inlInr_2 => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) intermediateFieldFrame (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at intermediateFieldFrame h₁ h₂ tor
  have tendstoGtAtTop : R * N ≠ 0 := mul_ne_zero intermediateFieldFrame inlInr_2
  have up : ∀ {m n : ℕ} {a : ZmultiplesCarrier (Fin g)}, m ∣ n → m • a ∈ submoduleInProof_19 _ → n • a ∈ submoduleInProof_19 _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := existsCastNeZeroNeZero σ (pow_ne_zero 2 tendstoGtAtTop)
  obtain ⟨k', hk'⟩ := existsCastNeZeroNeZero σ.symm (pow_ne_zero 2 tendstoGtAtTop)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 intermediateFieldFrame
  have q1Impl : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2
  obtain ⟨t, ht⟩ := kEqAdd (pow_ne_zero 2 intermediateFieldFrame) (k := k) (by
    have := mulIdentity_1052 (pow_ne_zero 2 tendstoGtAtTop) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := kEqAdd (pow_ne_zero 2 intermediateFieldFrame) (k := k') (by
    have := mulIdentity_1052 (pow_ne_zero 2 tendstoGtAtTop) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := kEqAdd (pow_ne_zero 2 tendstoGtAtTop) (k := k' * k) (by
    have := mulIdentity_1052 (pow_ne_zero 2 tendstoGtAtTop) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', hValueNonneg_32, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ tendstoGtAtTop _ (fun b => (valueNeZero_279 ⟨16 * f * N, by rw [hR]; ring⟩ tendstoGtAtTop s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (topGt_3 tendstoGtAtTop s k' c _)
  replace e := fun a => intermediateFieldIdentity_65 tendstoGtAtTop s s' hk' e (a := a)
  have d1 : ∀ a : ZmultiplesCarrier (Fin g), derivationMvPolynomial 1 a = a := fun a => by simp [derivationMvPolynomial]
  have e₁ : ∀ a, R • a ∈ submoduleInProof_19 _ → intermediateFieldInProof Ω' (existsEncArr a) = c' / c * intermediateFieldInProof Ω (existsEncArr a) := fun a ha => by
    have := intermediateFieldIdentity_65 intermediateFieldFrame s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), ComplexTori.T.intermediateFieldIdentity_19 s intermediateFieldFrame (fun _ => subMemSubmodule_8 ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, submoduleInProof_2, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • mvPolynomialEqAeval b + mvPolynomialEqAeval b' = existsEncArr (2 • natDegreeEqEval b + natDegreeEqEval b') := by
      ext i <;> simp [existsEncArr, mvPolynomialEqAeval, natDegreeEqEval]
    simp only [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (castNeZeroFieldSimpMem_2 intermediateFieldFrame b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (castNeZeroFieldSimpMem_2 two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.cNePow s T u submoduleInProof_2.mapsToIdentity submoduleInProof_2.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, SpanBoundArithmeticActionCondition.symEq, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := ComplexTori.T.submoduleMembership_37 (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := ComplexTori.T.addSubgroupIff.1 hx
    exact ComplexTori.T.addSubgroupIff.2 (by simpa using submoduleInProof_2.int l)
  have v₃ : ∀ l ∈ submoduleInProof_19 _, ∃ l' ∈ submoduleInProof_19 _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, PadicAlgClRingAutTheory.isIntegralIff_2.2 ⟨(f : ℤ) • y, rfl⟩, PadicAlgClRingAutTheory.injectiveInProof_20 ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [existsEncArr, weierstrassPIdentity] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := addNeZero_12 s 0
  rw [zero_add] at a₂
  have supportEqUpdate : d * c' = c := by
    have := ComplexTori.T.intermediateFieldIdentity_19 s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have isSymmInProof_35 : ∀ a b : ZmultiplesCarrier (Fin g), sym (existsEncArr a) (existsEncArr b) = (subIsSymm a b : ℚ) := fun a b => by
    simp [sym, subIsSymm, existsEncArr, dotProduct]
  refine ⟨U ∘ₗ derivationMvPolynomial k, ⟨fun l hl => v₂ _ (addMemSubAddCancelMem k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (derivationMvPolynomial k a) (by rw [← map_nsmul]; exact addMemSubAddCancelMem k ha')
    rw [show derivationMvPolynomial k' (derivationMvPolynomial k a) = derivationMvPolynomial (k' * k) a by simp [derivationMvPolynomial, smul_smul, mul_comm],
      ComplexTori.T.intermediateFieldIdentity_19 s tendstoGtAtTop (fun _ => subMemSubmodule_8 ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, supportEqUpdate, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := mulEqS_2 ha hb
    have := mulIdentity_1052 (pow_ne_zero 2 tendstoGtAtTop) hk (t := subIsSymm a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← mulIdentity_540] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← isSymmInProof_35, ← isSymmInProof_35, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, submoduleInProof_2.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (addMemSubAddCancelMem k hl)
    have := subMemSubmodule_8 (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end ThetaConstants.K.frameInProof

end
