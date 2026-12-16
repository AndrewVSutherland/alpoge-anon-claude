module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.ArithmeticCondition_3

namespace CoeCastHomNnnormOneTheory

theorem coeEvalEvalGt {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (polynomialAlgebraicNumbers c x F) = polynomialAlgebraicNumbers c (fun i => φ (x i)) F := by
  simp only [polynomialAlgebraicNumbers, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem castHomMvPolynomialGt {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    polynomialAlgebraicNumbers c (fun i => (t i : K)) F = ((polynomialAlgebraicNumbers c t F : ℚ) : K) := by
  have h := coeEvalEvalGt (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem evalIdentity_462 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    subInProof_4 c (fun i => (t i : K)) y P = (P.map (polynomialAlgebraicNumbers c t)).eval₂ (Rat.castHom K) y := by
  rw [subInProof_4, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact castHomMvPolynomialGt c t F

theorem evalCastRingHom_8 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem evalEqZ {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem isIntegralInProof_167 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (hValuePos_4 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, isMaximalInProof_12⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, isMaximalInProof_12, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [hValuePos_4, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem isIntegralEval_3 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (hValuePos_4 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have hjb : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have valuationSubringInProof_116 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (valuationSubringInProof_116.pow _)).mul (hValuePos_4.pow _)

theorem normLeMax (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have oneLeExpExp : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero oneLeExpExp
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem evalLeNatDegree (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum htermImpl).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem expBound_17 {x : ℤ} {J : ℝ} (h : intLogHeight x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [intLogHeight] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem expDen {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end CoeCastHomNnnormOneTheory

open CoeCastHomNnnormOneTheory

def coeCastHom (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem vNeIsIntegral {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) {k b : ℕ} (hk : 0 < k) (hkbImpl : k ≤ b)
    (hsbImpl : s ≤ b) (hdl : Bounded b 𝓜.dl) (hW : NatDegreeBoundedDegreeCondition b 𝓜.W) (hOneIdentity_13 : ∀ f, NatDegreeBoundedDegreeCondition b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (hJImpl : 1 ≤ J)
    (hκ : ∀ g, intLogHeight (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (hValueNeZero_26 : polynomialAlgebraicNumbers κ t 𝓜.dl ≠ 0)
    (hValuePos_4 : subInProof_4 κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ intLogHeight v ≤ coeCastHom b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (coeCastHom b * J) := by
  have hE2Impl : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have hE1 : 1 ≤ Real.exp J := by linarith
  have hAlgebraMapIdentity_47 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (expBound_17 (hκ g)).trans (le_self_pow₀ hE1 (by omega))
  have htbImpl : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := expDen (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ hE1 hkbImpl), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact hAlgebraMapIdentity_47 g
    · exact (htbImpl i).1
  have hbdImpl : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, Bounded b F →
      |((polynomialAlgebraicNumbers κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← castHomMvPolynomialGt]
    simp only [polynomialAlgebraicNumbers, coe_eval₂Hom]
    refine (evalCastRingHom_8 F _ (one_le_pow₀ hE1) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hE2Impl b)
  set argInProof_2 : ℕ := ∏ i, (t i).den with argDen
  have hProdNeZeroIffDistinct : argInProof_2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have hNdImpl : (argInProof_2 : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [argDen, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (htbImpl i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ hE1 (Nat.mul_le_mul hkbImpl hsbImpl)
  have hxq : ∀ v, ∃ z : ℤ, (argInProof_2 : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨argInProof_2 * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ argInProof_2 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have hclr : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((argInProof_2 ^ b : ℕ) : ℚ) * polynomialAlgebraicNumbers κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := evalEqZ F _ argInProof_2 hxq hF
    exact ⟨z, by push_cast; simpa [polynomialAlgebraicNumbers] using hz⟩
  have hD : ((argInProof_2 ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNdImpl b
  obtain ⟨z, hz⟩ := hclr 𝓜.dl hdl.1
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    have hD0 : ((argInProof_2 ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hProdNeZeroIffDistinct)
    exact mul_ne_zero hD0 hValueNeZero_26 (by simpa using hz)
  have hLogLeR_2 : (z : ℝ) = ((argInProof_2 ^ b : ℕ) : ℝ) * ((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have hz1Impl : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0Impl
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [hLogLeR_2, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (hbdImpl _ hdl) (abs_nonneg _) (by positivity)
  have hMonicIdentity_5 : (𝓜.W.map (polynomialAlgebraicNumbers κ t)).Monic := 𝓜.monic.1.map _
  have hNNRealIdentity_4 : (𝓜.W.map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← evalIdentity_462]; exact hValuePos_4
  have hcoefImpl : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition b P → ∀ j,
      |(((P.map (polynomialAlgebraicNumbers κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact hbdImpl _ (hP.2 j)
  have hPolynomialMvPolynomial_6 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition b P → ∀ j,
      ∃ z : ℤ, ((argInProof_2 ^ b : ℕ) : ℚ) * (P.map (polynomialAlgebraicNumbers κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact hclr _ (hP.2 j).1
  have hIsIntegralIdentity_40 : IsIntegral ℤ (((argInProof_2 ^ b : ℕ) : L) * ϑ) :=
    isIntegralInProof_167 _ hMonicIdentity_5 _ (fun j _ => hPolynomialMvPolynomial_6 _ hW j) ϑ hNNRealIdentity_4
  have hCastNeZeroDistinct_7 : ((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hValueNeZero_26
  have hvalImpl : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom L) ϑ / ((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [ModelInProof.val]
    rw [evalIdentity_462, castHomMvPolynomialGt]
  set v : ℤ := z * ((argInProof_2 ^ b : ℕ) : ℤ) ^ b with gramSchmidtNormedInProof_2
  have hv0Impl : v ≠ 0 := mul_ne_zero hz0Impl (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ hProdNeZeroIffDistinct))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ coeCastHom b := by
    rw [gramSchmidtNormedInProof_2]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (argInProof_2 : ℝ) ^ b)]
    have hD' : ((argInProof_2 : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((argInProof_2 : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ coeCastHom b := pow_le_pow_right₀ hE1 (by unfold coeCastHom; exact Nat.le_add_right _ _)
  refine ⟨v, hv0Impl, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [intLogHeight]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv0Impl
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ coeCastHom b) := Real.log_le_log (by linarith) hvb
      _ = coeCastHom b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((argInProof_2 ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom L) ϑ := by
      have hIntermediateFieldMembership : (z : L) = ((argInProof_2 ^ b : ℕ) : L) * ((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [hvalImpl, gramSchmidtNormedInProof_2]
      push_cast
      push_cast at hIntermediateFieldMembership
      rw [hIntermediateFieldMembership]
      field_simp
      ring
    rw [heq]
    exact isIntegralEval_3 _ ((Polynomial.natDegree_map_le).trans (hOneIdentity_13 a).1) _ (hPolynomialMvPolynomial_6 _ (hOneIdentity_13 a)) ϑ hIsIntegralIdentity_40
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ hNNRealIdentity_4
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ hE1
    have hBStrictBound := normLeMax _ hMonicIdentity_5 hM (fun j _ => hcoefImpl _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have hdegImpl : ((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (hOneIdentity_13 a).1
    have hHcoefIdentity_2 := evalLeNatDegree ((𝓜.el a).map (polynomialAlgebraicNumbers κ t)) (by linarith) (hcoefImpl _ (hOneIdentity_13 a)) (τ ϑ) hBStrictBound
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) hE2Impl b)
    set PbImpl : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with expInProof_168
    have hPb : ‖((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ PbImpl := by
      refine hHcoefIdentity_2.trans ?_
      have hd1Impl : (((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast hdegImpl
        linarith
      have arithmeticCondition_166 : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) hdegImpl).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [expInProof_168]
      gcongr
      exact hd1Impl.trans hb1
    have hNormEqNormRatCast : ‖(((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℂ))‖ = |((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have hAbsPosIdentity_3 : 0 < |((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hValueNeZero_26)
    have hArgIdentity_7 : |(z : ℝ)| = ((argInProof_2 ^ b : ℕ) : ℝ) * |((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [hLogLeR_2, abs_mul, Nat.abs_cast]
    rw [hvalImpl, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, hNormEqNormRatCast, div_le_iff₀ hAbsPosIdentity_3,
      Real.exp_nat_mul]
    have hValueNonneg_122 : 0 ≤ PbImpl := by positivity
    calc ‖((𝓜.el a).map (polynomialAlgebraicNumbers κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ PbImpl := hPb
      _ ≤ PbImpl * |(z : ℝ)| := le_mul_of_one_le_right hValueNonneg_122 hz1Impl
      _ = (PbImpl * ((argInProof_2 ^ b : ℕ) : ℝ)) * |((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ)| := by rw [hArgIdentity_7]; ring
      _ ≤ Real.exp J ^ coeCastHom b * |((polynomialAlgebraicNumbers κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc PbImpl * ((argInProof_2 ^ b : ℕ) : ℝ) ≤ PbImpl * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [expInProof_168]; ring
          _ ≤ Real.exp J ^ coeCastHom b := pow_le_pow_right₀ hE1 (by unfold               coeCastHom; exact Nat.le_add_left _ _)

theorem factorialBoundFactorial : MvPolynomialFactorialCondition := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, hOneIdentity_13⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((atTopBoundedDegree 𝓜.dl).and
    ((atTopInProof_25 𝓜.W).and (Filter.eventually_all.2 fun f => atTopInProof_25 (𝓜.el f))))).exists
  refine ⟨coeCastHom b, 1, fun J κ t L _ _ ϑ hJImpl hκ _ ht hValueNeZero_26 hValuePos_4 => ?_⟩
  exact vNeIsIntegral 𝓜 hk (by omega) (by omega) hdl hW hOneIdentity_13 (by exact_mod_cast hJImpl) hκ ht hValueNeZero_26 hValuePos_4

end Arithmetic.WittVectorMethod.BlowupSubstitution
