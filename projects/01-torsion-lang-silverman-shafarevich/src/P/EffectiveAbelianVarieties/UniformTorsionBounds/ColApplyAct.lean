import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelModularVarieties.LieNormalizers.DenseRangeDifferentiable
import P.MumfordTateHeights.ThetaFunctions.FinrankPosTransLe
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.TransposeMulSingleOneDotProductTheory
open Matrix ChartsAndUniformization ThetaCharacteristics.K subgroupInProof_3
open SiegelModularVarieties (idealMvPowerSeries_2 SrcTgtCoreConditionToRData pNeEval)
open AlgebraicNumberSetting (AlgebraicNumbers)
variable {h : ℕ}

def co : (idealMvPowerSeries_2 h → ℚ) ≃ₗ[ℚ] ZmultiplesCarrier (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem inrIdentity_25 (y : idealMvPowerSeries_2 h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem iffSubmodule {y : idealMvPowerSeries_2 h → ℚ} : co y ∈ submoduleInProof_19 (Fin h) ↔ ∃ m : idealMvPowerSeries_2 h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [submoduleInProof_19, AddSubgroup.mem_prod, inrIdentity_25, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem inrIdentityDotProductEq (x y : idealMvPowerSeries_2 h → ℚ) : subIsSymm (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [subIsSymm, inrIdentity_25, J, dotProduct, mulVec, one_apply]
theorem matrixIdentity_279 (W : SiegelModularVarieties.Pt h) (y : idealMvPowerSeries_2 h → ℚ) : mapsToIdentity W (existsEncArr (co y)) = SiegelModularVarieties.matrixInProof_36 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [mapsToIdentity, existsEncArr, inrIdentity_25, SiegelModularVarieties.matrixInProof_36, ThetaCharacteristics.K.ofRealIdentity, mulVec, dotProduct, one_apply, add_comm]
theorem mulIdentity_1168 (z : ℂ) : SiegelModularVarieties.ex z = ThetaCharacteristics.K.ex (2 * z) := by rw [SiegelModularVarieties.ex, ThetaCharacteristics.K.ex]; congr 1; ring
theorem intermediateFieldIdentity_69 {W : SiegelModularVarieties.Pt h} (s : W.IsSymm) (y : idealMvPowerSeries_2 h → ℚ) : SiegelModularVarieties.polynomialMvPolynomial W y = intermediateFieldInProof W (existsEncArr (co y)) := by
  rw [SiegelModularVarieties.polynomialMvPolynomial, intermediateFieldInProof, aevalIdentity_4, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : ThetaCharacteristics.K.ofRealIdentity (existsEncArr (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [ThetaCharacteristics.K.ofRealIdentity, existsEncArr, inrIdentity_25]
  have e₂ : ThetaCharacteristics.K.ofRealIdentity (existsEncArr (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [ThetaCharacteristics.K.ofRealIdentity, existsEncArr, inrIdentity_25]
  rw [mapsToIdentity, e₁, e₂, ThetaCharacteristics.K.ex, ThetaCharacteristics.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change SiegelModularVarieties.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [SiegelModularVarieties.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem matrixIdentity_225 {W : SiegelModularVarieties.Pt h} (s : W ∈ pNeEval h) :
    SiegelModularVarieties.matrixInProof_36 W * (-SiegelModularVarieties.ofRealIdentity W).map Complex.ofReal = Complex.I • SiegelModularVarieties.matrixInProof_36 W := by
  obtain ⟨-, a, -, -, b⟩ := (SiegelModularVarieties.coefficientNormInProof_2 h).1 W s
  have c : (SiegelModularVarieties.ofRealIdentity W).map Complex.ofReal * fromRows W (1 : SiegelModularVarieties.Pt h) = _ := (b _).2 rfl
  have e : SiegelModularVarieties.matrixInProof_36 W = (fromRows W (1 : SiegelModularVarieties.Pt h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [SiegelModularVarieties.matrixInProof_36, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-SiegelModularVarieties.ofRealIdentity W).map Complex.ofReal = ((SiegelModularVarieties.ofRealIdentity W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem castInProof_20 {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem mulIdentity_1193 (x y : idealMvPowerSeries_2 h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← castInProof_20, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem idealIdentity_2 {N : ℕ} (a : 0 < N) {k : ℤ} {u : SiegelModularVarieties.matrixSymplecticGroup h ℤ} {i l : idealMvPowerSeries_2 h}
    (q : SiegelModularVarieties.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      SiegelModularVarieties.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := SiegelModularVarieties.ThetaGaloisAction.expIdentity_7 q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem mulMemOfReal {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem submoduleMembership_100 {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : idealMvPowerSeries_2 h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ submoduleInProof_19 (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, iffSubmodule]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem logLeLogHeight {e : AlgebraicNumbers →+* ℂ} {ε θ c} {W : SiegelModularVarieties.Pt h} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : AlgebraicNumbers → AlgebraicNumbers}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h)) (act : ∀ N ≠ 0, ComplexTori.SubmoduleCondition_5 ε θ γ N (U N))
    (zModIdentity : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ submoduleInProof_19 _ → U N a - U N' a ∈ submoduleInProof_19 _) :
    ∃ u, SrcTgtCoreConditionToRData σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : SiegelModularVarieties.matrixSymplecticGroup h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : idealMvPowerSeries_2 h => iffSubmodule.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (iffSubmodule.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (algebraicNumbersNeZero minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨minpolyIdentity.sg, minpolyIdentity.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := zModIdentity N N' a.ne' b _ (submoduleMembership_100 dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← castInProof_20, ← castInProof_20, iffSubmodule] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := SiegelModularVarieties.MumfordTateBounds.isPrimitiveRoot (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (SiegelModularVarieties.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (SiegelModularVarieties.ex (1 / N)) = SiegelModularVarieties.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← SiegelModularVarieties.ThetaGaloisAction.powEqMul_4, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (submoduleMembership_100 dvd_rfl a.ne' (Pi.single i 1))).2 _
      (submoduleMembership_100 (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : idealMvPowerSeries_2 h → ℤ, e (ε (subIsSymm (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        SiegelModularVarieties.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [minpolyIdentity.ex, mulIdentity_1168, inrIdentityDotProductEq, mulIdentity_1193]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : idealMvPowerSeries_2 h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← castInProof_20, ← castInProof_20, s2, mulVec_smul, v, v, SiegelModularVarieties.ThetaGaloisAction.powEqMul_4, map_zpow₀, hk',
      ← SiegelModularVarieties.ThetaGaloisAction.powEqMul_4] at q
    exact idealIdentity_2 a q
  · rw [intermediateFieldIdentity_69 minpolyIdentity.sg.1, intermediateFieldIdentity_69 minpolyIdentity.sg.1, castInProof_20, hu N' a.ne', minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, map_mul, ← hσ,
      ((act N' a.ne').2 _ (submoduleMembership_100 (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end TorsionPoints.P.TransposeMulSingleOneDotProductTheory
