import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Submodule
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ExistsIsThetaCastSmulEqNsmul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.IsHomogeneousIffClosure
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.SumNeLogHeight
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IdealMvPolynomialCutMoveDataTor
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ElimCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableFactorial

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K Height Module

def framesInProof (b k : ℕ) : ℕ := 16 * k * denseInProof b (16 * k) * k

def framesInProof_2 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ denseInProof b (16 * k)) ^ 2 *
    (actionInProof_2 B (denseInProof b (16 * k) * actionInProof_2 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + denseInProof b (16 * k) + actionInProof_2 B B * n + n

theorem mulLeMulPowLePowLeftLe {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : denseInProof g N ≤ denseInProof b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : snocLast} [NumberField K]

theorem zMemAlgebraMap (e : AlgebraicNumbers →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K AlgebraicNumbers)).range := by
  obtain ⟨w, rfl⟩ := xIdentity_10 e hz
  refine ⟨⟨w, AllData.aMemRange fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := ComplexTori.T.existsHeightOneSpectrumAsIdeal e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem ltPowSelfMulHeight (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    LogHeightFoldrCondition (3 ^ H) (flatMapComputableGt ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := foldrEqZero i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact mulHeightLePow (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.logHeightBound_24 (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition) {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
    {g k b n B : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x) :
    XIdentityAlgebraicNumbersCondition (framesInProof_2 b n k B) (logHeight₁ · ≤ framesInProof_2 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : framesInProof g k ≠ 0 := by
    unfold framesInProof denseInProof
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := UniformlyEncardCondition.existsOrbitLin M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existsIsThetaCastSmulEqNsmul
  obtain ⟨A', ch, iso, origin, points⟩ := flatLeCard frames linear cover s model fun i => (hψ i).isAlgebraicAdjoin
  have zero : X.map (framesInProof g k • 0) = 0 := by simp
  choose o ho using fun i => zMemAlgebraMap (K := K) e ((hψ i).low 0 zero).isAlgebraicAdjoin_4 fun σ => by
    simpa using s.subsingletonElimInProof σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := mulLeMulPowLePowLeftLe (N := 16 * k) (by omega) hg
  have value (v : (Fin (denseInProof g (16 * k)) → Fin m) → K) (y : Fin m → AlgebraicNumbers) :
      e (∑ μ, (v μ : AlgebraicNumbers) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K AlgebraicNumbers) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine XIdentityAlgebraicNumbersCondition.originPoints ⟨m, by unfold framesInProof_2; omega, denseInProof g (16 * k),
    by unfold framesInProof_2; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K AlgebraicNumbers) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ framesInProof_2 b n k B}, origin _ (funext ho), fun i => ?_, fun _ hvImpl => hvImpl.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (actionInProof_2 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, framesInProof_2]
    omega
  · rintro ⟨z, a, hz⟩ v hvImpl
    obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, hvImpl.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.isHomogeneousIffClosure s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, hvImpl⟩ := s.sumNeLogHeight_2 M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicNumbers))
      (fun _ => zMemAlgebraMap e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (hvImpl μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, framesInProof_2, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold actionInProof_2
      gcongr

attribute [local irreducible] Computable in
theorem computableGt_41 {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => framesInProof_2 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = denseInProof (b n) (16 * k n) :=
    ⟨_, by unfold denseInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = actionInProof_2 (B n) (B n) :=
    ⟨_, by unfold actionInProof_2; fun_prop, fun _ => rfl⟩
  simp only [framesInProof_2, ← e, ← e']
  unfold actionInProof_2
  fun_prop

attribute [local irreducible] Computable in
theorem coversMulIdentity {β : ℕ → ℕ} (hβ : Computable β) (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (covers : ElimCondition_2 β) (mulIdentity_79 : ComputableEvalIdentityCondition β) : ComputableNumberFieldCondition_11 β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, mulIdentity_79⟩ := mulIdentity_79
  have h₁ : Computable fun n => framesInProof (β n) (k n).factorial := by
    unfold framesInProof denseInProof
    fun_prop
  have h₂ : Computable fun n => B n (framesInProof (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = framesInProof_2 (β n) n (k n).factorial (B n (framesInProof (β n) (k n).factorial)) :=
    ⟨_, computableGt_41 hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computableGtPow_2.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := mulIdentity_79 n (framesInProof (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (framesInProof (dim A) (k n).factorial) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have polynomialMvPolynomial_10 {x : K} := ltPowSelfMulHeight (H := H n) (x := x) (e.comp (algebraMap K AlgebraicNumbers))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.logHeightBound_24 frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => polynomialMvPolynomial_10 (s₂ i), fun Q hQ μ => polynomialMvPolynomial_10 (s₃ Q hQ μ), s₄⟩

end ExplicitAbelianVarieties
