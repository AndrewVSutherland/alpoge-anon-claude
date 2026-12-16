import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.toJInProof
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def mvPolynomialPolynomial_3 (R : Type) [Ring R] (g : ℕ) : SiegelModularVarieties.matrixSymplecticGroup g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem mulEqOne_58 (R : Type) [Ring R] : mvPolynomialPolynomial_3 R g * mvPolynomialPolynomial_3 R g = 1 := by
  unfold mvPolynomialPolynomial_3; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem diagonalTransposeEq (R : Type) [Ring R] : (mvPolynomialPolynomial_3 R g)ᵀ = mvPolynomialPolynomial_3 R g := diagonal_transpose _

theorem unfoldDiagonalMapEq (R : Type) [Ring R] : adjoinEqA R (mvPolynomialPolynomial_3 ℤ g) = mvPolynomialPolynomial_3 R g := by
  unfold adjoinEqA mvPolynomialPolynomial_3; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem mulIdentity_979 (R : Type) [CommRing R] : mvPolynomialPolynomial_3 R g * J (Fin g) R * mvPolynomialPolynomial_3 R g = -J (Fin g) R := by
  unfold mvPolynomialPolynomial_3; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def filterInProof_4 (w : SiegelModularVarieties.idealMvPowerSeries_2 g → ℚ) : SiegelModularVarieties.idealMvPowerSeries_2 g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem conjIdentity_5 (z : ℂ) : conj (SiegelModularVarieties.ex z) = SiegelModularVarieties.ex (-conj z) := by
  unfold SiegelModularVarieties.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem unfoldExpNegEq (z : ℂ) : SiegelModularVarieties.ex (-z) = (SiegelModularVarieties.ex z)⁻¹ := by
  unfold SiegelModularVarieties.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem conjIdentity_30 {z : ℂ} (h : conj z = z) : conj (SiegelModularVarieties.ex z) = (SiegelModularVarieties.ex z)⁻¹ := by
  rw [conjIdentity_5, h, unfoldExpNegEq]

theorem conjIdentity_18 (τ : SiegelModularVarieties.Pt g) (w : SiegelModularVarieties.idealMvPowerSeries_2 g → ℚ) : SiegelModularVarieties.polynomialMvPolynomial (-(τ.map conj)) (filterInProof_4 w) = conj (SiegelModularVarieties.polynomialMvPolynomial τ w) := by
  unfold SiegelModularVarieties.polynomialMvPolynomial
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [conjIdentity_5]
  congr 1
  simp only [filterInProof_4, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem conjIdentity_21 (τ : SiegelModularVarieties.Pt g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem leTopEqFinrankBound (τ : SiegelModularVarieties.Pt g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem conjMembership {τ : SiegelModularVarieties.Pt g} (h : τ ∈ SiegelModularVarieties.pNeEval g) : -(τ.map conj) ∈ SiegelModularVarieties.pNeEval g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [leTopEqFinrankBound]; exact h.2

theorem conjEqMul_2 (τ : SiegelModularVarieties.Pt g) : SiegelModularVarieties.ofRealIdentity (-(τ.map conj)) = -(mvPolynomialPolynomial_3 ℝ g * SiegelModularVarieties.ofRealIdentity τ * mvPolynomialPolynomial_3 ℝ g) := by
  unfold SiegelModularVarieties.ofRealIdentity; rw [conjIdentity_21, leTopEqFinrankBound]
  unfold mvPolynomialPolynomial_3
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem matrixIffMulAssoc {N : ℕ} {A B : SiegelModularVarieties.matrixSymplecticGroup g ℤ} (h : SiegelModularVarieties.CoreCondition N A B) (X Y : SiegelModularVarieties.matrixSymplecticGroup g ℤ) :
    SiegelModularVarieties.CoreCondition N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem coreCondition_19 {N : ℕ} {A B : SiegelModularVarieties.matrixSymplecticGroup g ℤ} (h : SiegelModularVarieties.CoreCondition N A B) : SiegelModularVarieties.CoreCondition N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem filterIdentity_49 (N : ℕ) (v : SiegelModularVarieties.idealMvPowerSeries_2 g → ℤ) :
    (fun i => (((mvPolynomialPolynomial_3 ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = filterInProof_4 (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [filterInProof_4, mvPolynomialPolynomial_3, mulVec_diagonal, neg_div]

theorem conjGtMul {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : SiegelModularVarieties.Pt g}
    {u : ℕ → SiegelModularVarieties.matrixSymplecticGroup g ℤ} (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ₀ τ τ u) :
    SiegelModularVarieties.SrcTgtCoreConditionToRData σ (-(τ.map conj)) (-(τ.map conj)) (fun N => mvPolynomialPolynomial_3 ℤ g * u N * mvPolynomialPolynomial_3 ℤ g) where
  src := conjMembership m.src
  tgt := conjMembership m.src
  zModIdentity N N' h0 hd := matrixIffMulAssoc (m.zModIdentity N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, conjIdentity_30 (by simp), map_inv₀, hk, map_inv₀, conjIdentity_30 (by simp), inv_inv]
    · have e1 : (mvPolynomialPolynomial_3 ℤ g * u N * mvPolynomialPolynomial_3 ℤ g)ᵀ * J (Fin g) ℤ * (mvPolynomialPolynomial_3 ℤ g * u N * mvPolynomialPolynomial_3 ℤ g) =
          -(mvPolynomialPolynomial_3 ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * mvPolynomialPolynomial_3 ℤ g) := by
        rw [transpose_mul, transpose_mul, diagonalTransposeEq]
        have e2 : mvPolynomialPolynomial_3 ℤ g * ((u N)ᵀ * mvPolynomialPolynomial_3 ℤ g) * J (Fin g) ℤ * (mvPolynomialPolynomial_3 ℤ g * u N * mvPolynomialPolynomial_3 ℤ g) =
            mvPolynomialPolynomial_3 ℤ g * (u N)ᵀ * (mvPolynomialPolynomial_3 ℤ g * J (Fin g) ℤ * mvPolynomialPolynomial_3 ℤ g) * u N * mvPolynomialPolynomial_3 ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, mulIdentity_979]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have e3Impl : -(mvPolynomialPolynomial_3 ℤ g * (k • J (Fin g) ℤ) * mvPolynomialPolynomial_3 ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, mulIdentity_979, smul_neg, neg_neg]
      rw [e1, ← e3Impl]
      exact coreCondition_19 (matrixIffMulAssoc hk' _ _)
  val := by
    obtain ⟨κ, hκ, hvImpl⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = mvPolynomialPolynomial_3 ℤ g *ᵥ (mvPolynomialPolynomial_3 ℤ g *ᵥ y) := by rw [mulVec_mulVec, mulEqOne_58, one_mulVec]
    have hu : (mvPolynomialPolynomial_3 ℤ g * u N' * mvPolynomialPolynomial_3 ℤ g) *ᵥ y = mvPolynomialPolynomial_3 ℤ g *ᵥ (u N' *ᵥ (mvPolynomialPolynomial_3 ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = filterInProof_4 (fun i => (((mvPolynomialPolynomial_3 ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact filterIdentity_49 N _
    rw [hu, filterIdentity_49, l1, conjIdentity_18, hs, Complex.conj_conj, hvImpl N N' hN' hd, map_mul, conjIdentity_18]

theorem mulIdentity_25 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι TorsionPoints.subringZMod) (b : Matrix ι μ TorsionPoints.subringZMod) :
    TorsionPoints.fractionRingAlgebraMap n (a * b) = TorsionPoints.fractionRingAlgebraMap n a * TorsionPoints.fractionRingAlgebraMap n b := by
  ext i j; simp [TorsionPoints.fractionRingAlgebraMap, mul_apply]

theorem zModIdentity_71 {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : TorsionPoints.fractionRingAlgebraMap n (adjoinEqA TorsionPoints.subringZMod a) = adjoinEqA (ZMod n) a := by
  ext i j; simp [TorsionPoints.fractionRingAlgebraMap, adjoinEqA]

end TorsionPoints.P.toJInProof

open Matrix ComplexConjugate TorsionPoints.P.toJInProof in
theorem TorsionPoints.P.torsionPoints_23 : TorsionPoints.GrpOverCondition_3 := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, hJImpl, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * mvPolynomialPolynomial_3 ℤ h, hh, conjMembership hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (TorsionPoints.adjoinEqA ℚ (φ i * mvPolynomialPolynomial_3 ℤ h))ᵀ * -E * TorsionPoints.adjoinEqA ℚ (φ i * mvPolynomialPolynomial_3 ℤ h) =
        -(mvPolynomialPolynomial_3 ℚ h * ((TorsionPoints.adjoinEqA ℚ (φ i))ᵀ * E * TorsionPoints.adjoinEqA ℚ (φ i)) * mvPolynomialPolynomial_3 ℚ h) := by
      intro i; rw [TorsionPoints.mulIdentity_14, unfoldDiagonalMapEq, transpose_mul, diagonalTransposeEq]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hJImpl,
      mulIdentity_979, neg_neg]
  · intro i
    dsimp only
    rw [show (L.grpOver c).j = -L.j from rfl]
    rw [TorsionPoints.mulIdentity_14, unfoldDiagonalMapEq, conjEqMul_2, neg_neg]
    have e := hj i
    calc TorsionPoints.adjoinEqA ℝ (φ i) * mvPolynomialPolynomial_3 ℝ h * (mvPolynomialPolynomial_3 ℝ h * SiegelModularVarieties.ofRealIdentity τ * mvPolynomialPolynomial_3 ℝ h)
        = -(TorsionPoints.adjoinEqA ℝ (φ i) * -SiegelModularVarieties.ofRealIdentity τ) * mvPolynomialPolynomial_3 ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (TorsionPoints.adjoinEqA ℝ (φ i)) (mvPolynomialPolynomial_3 ℝ h) (mvPolynomialPolynomial_3 ℝ h), mulEqOne_58, Matrix.mul_one]
      _ = -L.j * (TorsionPoints.adjoinEqA ℝ (φ i) * mvPolynomialPolynomial_3 ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', hmkImpl, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨TorsionPoints.adjoinEqA TorsionPoints.subringZMod (mvPolynomialPolynomial_3 ℤ h) * u * TorsionPoints.adjoinEqA TorsionPoints.subringZMod (mvPolynomialPolynomial_3 ℤ h), ⟨fun N => mvPolynomialPolynomial_3 ℤ h * u' N * mvPolynomialPolynomial_3 ℤ h, conjGtMul (hc σ) hmkImpl, ?_⟩, ?_⟩
    · intro N
      rw [mulIdentity_25, mulIdentity_25, zModIdentity_71, hrd N]
      dsimp only
      rw [TorsionPoints.mulIdentity_14, TorsionPoints.mulIdentity_14]
    · intro i
      dsimp only
      rw [show (L.grpOver c).ρ σ = L.ρ (c σ) from rfl]
      rw [TorsionPoints.mulIdentity_14, unfoldDiagonalMapEq]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (TorsionPoints.adjoinEqA TorsionPoints.subringZMod (φ i)) (mvPolynomialPolynomial_3 TorsionPoints.subringZMod h) (mvPolynomialPolynomial_3 TorsionPoints.subringZMod h), mulEqOne_58, Matrix.mul_one, hu i]
