module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.BirationalDataCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationInProof_2)

namespace AbsNeZeroModulusTheory

theorem valueEqZero_439 : intLogHeight 0 = 0 := by
  simp [intLogHeight]

theorem logIdentity_67 {x : ℤ} (hx : x ≠ 0) : intLogHeight x = Real.log |(x : ℝ)| := by
  unfold intLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem mulEqAdd_12 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : intLogHeight (x * y) = intLogHeight x + intLogHeight y := by
  rw [logIdentity_67 (mul_ne_zero hx hy), logIdentity_67 hx, logIdentity_67 hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem powEqMul_7 {x : ℤ} (hx : x ≠ 0) (m : ℕ) : intLogHeight (x ^ m) = m * intLogHeight x := by
  rw [logIdentity_67 (pow_ne_zero m hx), logIdentity_67 hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem logIdentity_3 {w : ℕ} (hw : 0 < w) : intLogHeight (w : ℤ) = Real.log w := by
  rw [logIdentity_67 (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem normEqFinrank_2 (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem bMemRange_2 (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem heightOneSpectrumEqFilter (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem addBound_653 {a d E K : ℕ} (hK : 2 ≤ K) {γ' J submoduleCompletionLen Lx H C D : ℝ} (hJImpl : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * submoduleCompletionLen) (hx : d * H ≤ Lx + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * submoduleCompletionLen + E * Lx) / J := by
  rw [le_div_iff₀ hJImpl]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hMulNonneg_4 : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem wittVectorIdentity_58 {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (hWT : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have htermImpl : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hCoefBound : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [htermImpl]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWT (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => hCoefBound i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, htermImpl]
  have := hG j
  nlinarith

end AbsNeZeroModulusTheory

open AbsNeZeroModulusTheory in
theorem bGtWide : BirationalDataCondition_5 := by
  intro bGt wide updateZMod bound point form bGtWide_3 hcoeff monInProof_3 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, hMon_8, hMon_11, hMon_6⟩ := bMemRange_2 σ κ
  obtain ⟨N, hTotalDegreeLeD, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := updateZMod d N n k a a' κ E hn
  obtain ⟨C, hC0Impl, hnInProof⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have ht0Impl : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := heightOneSpectrumEqFilter (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, hMon_10, hKBound_3, hK2, hKC, hMon_9, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨realInProof_96, continuousInProof_99, hCardEqBy_6⟩ := wide d (ArithmeticCarrier_2 α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have hcomapImpl : 0 < C + 1 := by linarith
  have hECImpl : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) hC0Impl
    nlinarith
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hContinuousOnIdentity_8, hρr, hEqInProof_46⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ realInProof_96 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (realInProof_96 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos continuousInProof_99 hcomapImpl) (lt_min (div_pos hr (by linarith)) (div_pos one_pos hECImpl)))
    · rw [mul_comm, ← le_div_iff₀ hcomapImpl]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ hECImpl]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, kInProof, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu hkill
  by_contra hform
  obtain ⟨hOneLeLogDiscr, hframesInProof⟩ := bGt F
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ ρ * J := hIP.discr
  have hJImpl : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hUnfoldIdentity_3 : ∀ y : 𝓞 F, 0 ≤ varLocalHeight y := fun y => (hframesInProof y 0).2.2.2.1
  have hClosureMembership : C * logDiscr F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * logDiscr F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 hC0Impl
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 hJImpl.le
      _ = r * J / 4 := by ring
  have hLogDiscrEqBy_8 : E * C * logDiscr F ≤ J / 2 := by
    have hE0 : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC0Impl
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * logDiscr F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 hE0
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 hJImpl.le
      _ = J / 2 := by ring
  have hMulBound_53 : ∀ b : μ → 𝓞 F, (∀ i, varLocalHeight (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra hb0Impl
    exact hform (form σ μ κ mon hMon_8 hMon_11 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr hJImpl).le hb hb0Impl hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, hdetImpl, hxC, hLogEqBy_18, hm, hMon_7, hP, hdegImpl⟩ :=
    hnInProof F hd ρ J c z τ M kInProof algebraMapInProof_148 hIP hMulBound_53
  have hden : derivationInProof_2 c (z ∘ .inl) den ≠ 0 := hIP.denNeZero
  have hInrDistinct_3 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have hInrDistinct_4 : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * derivationInProof_2 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with hPdef
  have wittVector_115 : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hInrDistinct_3 hden) hInrDistinct_4) hdetImpl)
  have hM0Impl := hIP.modulus.1
  have hNormNeMulNeZero : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero hM0Impl wittVector_115
  have hNormEqBy_4 : intLogHeight (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [mulEqAdd_12 hM0Impl wittVector_115]
    have h1 := hIP.modulus.2
    have h2 : intLogHeight (Algebra.norm ℤ P) ≤ d * varLocalHeight P := by
      rw [← hd]
      exact (hframesInProof P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right hMon_9 hJImpl.le
    nlinarith
  have hNormEqBy_45 : Algebra.norm ℤ (derivationInProof_2 c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [hPdef, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', hInlIdentity_32, hArithmeticCarrierInl⟩ : ∃ τ' : ArithmeticCarrier_2 α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = varLocalHeight (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => varLocalHeight (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have hInlIdentity_53 : τ' ∘ Sum.inl = τ := funext hInlIdentity_32
  have hsize : ∀ l, varLocalHeight (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [hInlIdentity_32, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (hUnfoldIdentity_3 _).trans h1) hJImpl
      exact ⟨h1, h2.trans (by exact_mod_cast hKBound_3), h0, by linarith⟩
    · rw [hArithmeticCarrierInl]
      have h1 : varLocalHeight (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ hJImpl]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ hJImpl.ne').ge, h1.trans hKC, div_nonneg (hUnfoldIdentity_3 _) hJImpl.le, by linarith⟩
  have hMulEqMulLeMulOfNonnegRight_9 : C * ρ * J ≤ realInProof_96 * J := mul_le_mul_of_nonneg_right (by nlinarith) hJImpl.le
  have hDenBound : ∀ q, (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, varLocalHeight ((mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ realInProof_96 * J) ∧
      eval x (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (hdegImpl q).1.trans hKC, fun m => ((hdegImpl q).2 m).trans hMulEqMulLeMulOfNonnegRight_9, hrel q⟩
  have hdisc : logDiscr F ≤ realInProof_96 * J := hMulLeOfLeOneLeftIdentity_2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hJImpl.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hInrDistinct_3
  have hNormDistinct : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, valueEqZero_439, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have hInrNonneg_2 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (intLogHeight (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, hArithmeticCarrierInl, hx2, map_mul, map_pow, map_pow,
      mulEqAdd_12 (pow_ne_zero _ hNormDistinct) (pow_ne_zero _ hN1), powEqMul_7 hNormDistinct, powEqMul_7 hN1]
    exact addBound_653 hK2 hJImpl hzu hMon_7 hLogDiscrEqBy_8
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, SubmoduleDenCondition p (ResidueGeometry.PrimeFieldClosure p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm hPDvdM hKpImpl i
    rw [hInlIdentity_53]
    refine hkill p (by omega) (fun h => hPDvdM (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine bGtWide_3 p (ResidueGeometry.PrimeFieldClosure p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [monInProof_3 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => hPDvdM (h.trans hNormEqBy_45)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, hPDvdM, hKpImpl, hnorm, -⟩ := hCardEqBy_6 F hd J x
      (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) hDenBound (fun _ _ => ⟨by show 1 ≤ K; omega, hInrNonneg_2⟩) hNormNeMulNeZero hNormEqBy_4
    obtain ⟨-, -, -, -, h, hNeInProof, hhom, -⟩ := key p ϕ hnorm hPDvdM hKpImpl ⟨0, hd1Impl⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
    obtain ⟨b, -⟩ := hMon_6 m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have hLogEqBy_68 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := hUnfoldIdentity_3 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have hInrEqLog_3 : varLocalHeight (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (hframesInProof 0 0).2.2.2.2.2.2.2.2.2, logIdentity_3 hw]
  have complexInProof_7 : intLogHeight (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, normEqFinrank_2, hd, powEqMul_7 (by exact_mod_cast hw.ne'), logIdentity_3 hw]
  have hInrEqLog_2 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [hArithmeticCarrierInl, hInrEqLog_3]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ hJImpl]
    linarith
  have hWT : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ hJImpl]
    exact hLogEqBy_18
  have tendstoAtTop_25 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [hArithmeticCarrierInl, div_le_iff₀ hJImpl, sub_mul, div_mul_cancel₀ _ hJImpl.ne']
    have := hm b i
    linarith
  have hFinrankEqFinrankPos : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
    linarith
  obtain ⟨hZeroGe_2, hInrInl, hInrInl_2⟩ : ∃ hZeroGe_2 : ℕ → ℝ, hZeroGe_2 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, hZeroGe_2 (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have hRels_4 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ hZeroGe_2 j ∧ hZeroGe_2 j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (intLogHeight (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← hInrInl] at hInrNonneg_2
      exact ⟨by show 1 ≤ K; omega, hInrNonneg_2⟩
    · show G j ≤ K ∧ 0 ≤ hZeroGe_2 (j + 1) ∧
        hZeroGe_2 (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (intLogHeight (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [hInrInl_2]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0Impl) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hFinrankEqFinrankPos)
            (hsize _).2.2.1))
      · rw [hInrInl_2, hInrEqLog_2, complexInProof_7, mul_div_assoc]
        exact wittVectorIdentity_58 (by omega) hr hWT hG j
  obtain ⟨p, hp, ϕ, hPDvdM, hKpImpl, hnorm, hvan⟩ := hCardEqBy_6 F hd J x
    (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' hZeroGe_2
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) hDenBound hRels_4 hNormNeMulNeZero hNormEqBy_4
  have hdvd := hk₀ K hMon_10 γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) hZeroGe_2 F c x p ϕ hnorm
    (fun i => hTotalDegreeLeD _ _) hMon_8 hMon_6 (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) tendstoAtTop_25
    (key p ϕ hnorm hPDvdM hKpImpl) hInrInl.ge (fun j _ => (hInrInl_2 j).ge) hvan
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact hPDvdM (dvd_mul_of_dvd_right hdvd M)

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
