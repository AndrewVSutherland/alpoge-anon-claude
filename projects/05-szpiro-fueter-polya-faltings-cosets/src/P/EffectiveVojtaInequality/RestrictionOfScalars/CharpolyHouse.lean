module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial

theorem aevalEqCoeff_4 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

variable {F : Type} [Field F] [NumberField F]

theorem exteriorPowerEqPowersetCard (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aevalEqCoeff_4 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

theorem rEqZero_5 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := exteriorPowerEqPowersetCard d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem fDvdR (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegImpl; omega
  rw [← modByMonic_eq_zero_iff_dvd hmonImpl]
  refine rEqZero_5 d θ b hb _ (hdegImpl ▸ natDegree_modByMonic_lt R hmonImpl hf1) ?_
  have e : R %ₘ f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (R %ₘ f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm

theorem polynomialIdentity_6 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm

theorem xEqY_64 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h

theorem linearIndependentGtPow_4 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => xEqY_64 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

theorem minpolyEqAeval (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegImpl]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (hmonImpl.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aevalEqCoeff_4 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this

theorem aevalIdentity_738 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (p %ₘ f) = aeval θ p := by
  have e : p %ₘ f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]

def powerBasisInProof_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hdpImpl⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem powerBasisEqPow_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (a : Fin d) : (powerBasisInProof_2 d θ hind hd hdpImpl).basis a = θ ^ (a : ℕ) :=
  (powerBasisInProof_2 d θ hind hd hdpImpl).basis_eq_pow a

theorem discrEqFinrank (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisInProof_2 d θ hind hd hdpImpl).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (powerBasisInProof_2 d θ hind hd hdpImpl).gen = θ := rfl
  rw [hg, minpolyEqAeval d θ hind f hmonImpl hdegImpl hf, derivative_map, aeval_map_algebraMap]

theorem mulEqSum_26 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisInProof_2 d (θ : F) hind hd hdpImpl).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialIdentity_6, hf]; rfl
  have hg : IsIntegral ℤ (powerBasisInProof_2 d (θ : F) hind hd hdpImpl).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegImpl; omega
  have hlt : (p %ₘ f).natDegree < d := hdegImpl ▸ natDegree_modByMonic_lt p hmonImpl hf1
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← aevalEqCoeff_4 θ d _ hlt]
  apply xEqY_64
  rw [polynomialIdentity_6, aevalIdentity_738 (θ : F) f hFMemIntermediateField p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (powerBasisInProof_2 d (θ : F) hind hd hdpImpl).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp

def matrixInProof_744 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem normIdentity_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := powerBasisEqPow_2 d θ hind hd hdpImpl
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegImpl; omega
  have hM : Algebra.leftMulMatrix (powerBasisInProof_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)) =
      (matrixInProof_744 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aevalIdentity_738 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((derivative f * X ^ (j : ℕ)) %ₘ f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) hmonImpl hf1
      omega
    rw [e]
    refine (exteriorPowerEqPowersetCard d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (matrixInProof_744 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (powerBasisInProof_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)))
        ((matrixInProof_744 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (powerBasisInProof_2 d θ hind hd hdpImpl).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have hdetImpl : (((matrixInProof_744 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (powerBasisInProof_2 d θ hind hd hdpImpl).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (matrixInProof_744 d f)
  have hLtInProof_10 : (matrixInProof_744 d f).det = (-1) ^ d * (matrixInProof_744 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (matrixInProof_744 d f).charpoly).comp (derivative f) +
      C ((matrixInProof_744 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (matrixInProof_744 d f).charpoly
    have : aeval θ (derivative f * (divX (matrixInProof_744 d f).charpoly).comp (derivative f) +
        C ((matrixInProof_744 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (matrixInProof_744 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := fDvdR d θ _ hb f hmonImpl hdegImpl hdpImpl hf _ hR
  refine ⟨(matrixInProof_744 d f).det, hdetImpl, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (matrixInProof_744 d f).charpoly).comp (derivative f)), ?_⟩
  rw [hLtInProof_10, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg

theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem honeImpl : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem hpowImpl (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeImpl
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))

theorem houseLePow_7 (d : ℕ) (θ : F) (f : ℤ[X]) (hdegImpl : f.natDegree = d) (hdpImpl : 0 < d) (M : ℝ) (hM0Impl : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (expInProof_149 : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aevalEqCoeff_4 θ d _ hlt]
  refine (scaleRootsIffEval _ _).trans ?_
  have htermImpl : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (houseBound_3 _ _).trans ?_
    apply mul_le_mul _ _ (houseNonneg _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) hM0Impl
    · refine (hpowImpl _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (houseNonneg _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ expInProof_149 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => htermImpl a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp

theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem aevalIdentityLeMax (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (hminImpl : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hminImpl, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

theorem powBoundInProof_1618 (d : ℕ) (hdpImpl : 0 < d) (N : ℤ) (H X : ℝ) (expInProof_149 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    intLogHeight N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpImpl
  have hd0Impl : (d : ℝ) ≠ 0 := by positivity
  have hH0 : H ≠ 0 := by positivity
  have hM0Impl : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hH0) (by norm_num)
  have hMdImpl : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero hM0Impl hd0Impl
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ hH0
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero hMdImpl hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ expInProof_149
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have e3Impl : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ expInProof_149
    have e4 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have e5 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le e4 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le e5 e3Impl)
  unfold intLogHeight
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul hd0Impl hX1, Real.log_mul hMdImpl hP, Real.log_mul hM0Impl hd0Impl,
      Real.log_mul (pow_ne_zero _ hH0) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdpImpl]; simp
  rw [hc] at h2
  have hLdNonneg : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Impl : 0 ≤ Real.log H := Real.log_nonneg expInProof_149
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) hl2Impl
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have i1Impl : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have i2Impl := mul_le_mul_of_nonneg_left i1Impl (show (0 : ℝ) ≤ d by positivity)
  have i3Impl : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have i4Impl := mul_le_mul_of_nonneg_right i3Impl (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith

end NormMulLeNormSumLeTheory

open NormMulLeNormSumLeTheory Polynomial NumberField in
theorem mvPolynomialDistinct_2 : NumberFieldPolynomialCondition_10 := by
  intro F _ _ d θ f hd hmonImpl hdegImpl oneLeExpExp hind hH
  have hdpImpl : 0 < d := hd ▸ Module.finrank_pos
  have hAlgebraicIndependentEqRestrict := linearIndependentGtPow_4 d θ hind
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialIdentity_6, oneLeExpExp]; rfl
  have hminImpl := minpolyEqAeval d (θ : F) hAlgebraicIndependentEqRestrict f hmonImpl hdegImpl hFMemIntermediateField
  obtain ⟨N, hN, A, B, hAB⟩ := normIdentity_2 d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl hFMemIntermediateField
  have indepInProof_45 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [polynomialIdentity_6, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAevalIdentity_108 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro inlInr
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, inlInr]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := rEqZero_5 d (θ : F) _ (powerBasisEqPow_2 d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl) _ hlt hY
    have hc := congrArg (fun p => Polynomial.coeff p (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← hdegImpl]; exact hmonImpl
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub hdpImpl]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := oneLeLogDiscr F
    have expInProof_149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := aevalIdentityLeMax d (θ : F) hd f hminImpl
    have logMax_18 := houseLePow_7 d (θ : F) f hdegImpl hdpImpl _ (by positivity) hc _ expInProof_149 (le_max_right _ _)
    have hnorm := normLeHouse_2 (aeval θ (derivative f))
    rw [polynomialIdentity_6, hd, ← indepInProof_45] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (houseNonneg _) logMax_18 _)
    have hb := powBoundInProof_1618 d hdpImpl N _ _ expInProof_149 hX hH hN'
    have e : intLogHeight ((-1) ^ (d * (d - 1) / 2) * N) = intLogHeight N := by
      unfold intLogHeight
      rw [Int.cast_mul, abs_mul, hAevalIdentity_108, one_mul]
    rw [e]
    exact hb
  · refine mulEqSum_26 d θ hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl oneLeExpExp _ ?_
    rw [discrEqFinrank d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl hFMemIntermediateField, ← hN]
    push_cast
    ring

end Arithmetic
