import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

section PairFilterLogUpdateCommData
variable (F : Type) [Field F] [NumberField F]

private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma valueNonneg_11 : 0 ≤ cfInProof F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)

private lemma expEqFinrank :
    Real.exp (logInProof_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * cfInProof F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logInProof_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * cfInProof F = cfInProof F + cfInProof F by ring, Real.exp_add]
  ring

private lemma oneBound_57 : 1 ≤ logInProof_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * cfInProof F) :=
    Real.one_le_exp (by linarith [valueNonneg_11 F])
  have h6Impl : (6 : ℝ) ≤ Real.exp (logInProof_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma expBound_143 : finrankExp F ≤ Real.exp (logInProof_4 F) := by
  rw [expEqFinrank]
  unfold finrankExp
  have h1 : Real.exp (cfInProof F) ≤ Real.exp (2 * cfInProof F) :=
    Real.exp_le_exp.mpr (by linarith [valueNonneg_11 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (cfInProof F)]

private lemma differentIdealNeHouse : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (logInProof_4 F) := by
  classical
  have hNeInProof : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hNeInProof with hI
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with discrInProof_5
  have hD : 1 ≤ D := discrBound F
  set t : ℝ := 3 * Real.exp (2 * cfInProof F) with adicAbvAddLeMax_2
  have ht0Impl : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have hd0Impl : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * cfInProof F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold cfInProof
      rw [← hSubEqD, ← discrInProof_5]
      field_simp
      push_cast
      ring
    rw [adicAbvAddLeMax_2, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [discrInProof_5, Nat.cast_natAbs]
  have hmkImpl : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← hSubEqD]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set matrixGt_3 : NNReal := ⟨t, ht0Impl⟩ with hNormEqLtOfLeOfLt
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← hSubEqD]
    calc ENNReal.ofReal (t ^ d) = ((matrixGt_3 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    refine lt_of_le_of_lt hmkImpl (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have hD2Impl : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := houseLeR F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [expEqFinrank, adicAbvAddLeMax_2]
    have hd2Impl : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * cfInProof F)]

private lemma finrankLeIndicatorIdentity_2 : finrank ℚ F ≤ 2 ^ indicatorIdentity_2 F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold indicatorIdentity_2; omega))

private lemma indicatorIdentityBound : 2 ≤ indicatorIdentity_2 F := by
  unfold indicatorIdentity_2; omega

end PairFilterLogUpdateCommData

section Bounds

private lemma powBoundInProof_919 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have h6Impl : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ h6Impl
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma addLePow_103 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

private lemma powBoundInProof_529 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have hY0Impl : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hY0Impl,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) hY0Impl]
    _ = _ := by ring

end Bounds

section SubmoduleConditionMatrixCondition
variable {F : Type} [Field F] [NumberField F]

private lemma unitAdapted {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H E)) : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.finsuppDistinct I).1, (f.finsuppDistinct I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.eNNRealLeMul I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end SubmoduleConditionMatrixCondition

private lemma valueIdentity_31 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : ExpCardCondition ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = valueImpl s c ∧
        ExpCardCondition ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold valueImpl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, phaseInProof, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, hJImpl⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, hJImpl⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB

theorem unfoldOneBound : ArithmeticAllDegreesFormCondition_20 := by
  unfold ArithmeticAllDegreesFormCondition_20 NumberFieldIndicatorIdentity
  intro hSpaceHchart_2 iffInProof_4 dvdTrans_3 hconstInProof_3 hMatrixIdentity_40 hComputable_3 F _ _ n K hn
  obtain ⟨δ, hValueNonneg, hByIdentity_23, hPowEqLeSelfPow_2⟩ := differentIdealNeHouse F
  obtain ⟨θ, hFinrankEqLeAbsSelf, hθ⟩ := hconstInProof_3 F δ hValueNonneg
  have hS := oneBound_57 F
  have hIcoMembership : house (θ : F) ≤ Real.exp (3 * logInProof_4 F) := by
    have h1 := expBound_143 F
    calc house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 := hFinrankEqLeAbsSelf
      _ ≤ Real.exp (logInProof_4 F) * Real.exp (logInProof_4 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * logInProof_4 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, hsvImpl, hoff, hP⟩ := hSpaceHchart_2 F K θ hIcoMembership
  set g : ℕ := indicatorIdentity_2 F with finitePlaceLog_9
  have hg : 2 ≤ g := indicatorIdentityBound F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := logInProof_4 F + Real.log ((K : ℝ) + 1) with logInProof_180
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with mixedEmbeddingInProof_2
  have hSubmoduleSubfieldIdentity_2 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have hLogIdentity_37 : logInProof_4 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (valueImpl s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hrel := dvdTrans_3 F r s ℓ Λ δ hP hByIdentity_23 (hPowEqLeSelfPow_2.trans (Real.exp_le_exp.mpr hLogIdentity_37))
  have hMvPolynomial_4 : ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v hsvImpl hsurj hMvPolynomial_4
  have hToBlocksEqSym := fun m => hMatrixIdentity_40 F r m s i₁ i₂ ℓ Λ δ hP hi hValueNonneg hPowEqLeSelfPow_2 hMvPolynomial_4 hax
  have hValueNonneg_25 : 0 ≤ ℓ := hP.size.1
  have hMulBound_27 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have hByIdentity_30 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPowEqLeSelfPow_6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have liftInProof_39 : 4 * n * Λ ≤ indicatorIdentityLog F n K := by
    unfold indicatorIdentityLog
    rw [← finitePlaceLog_9, ← logInProof_180, mixedEmbeddingInProof_2]
    nlinarith [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_6 hSubmoduleSubfieldIdentity_2, mul_nonneg (Nat.cast_nonneg n) hSubmoduleSubfieldIdentity_2]
  have hH2 : 2 * Λ ≤ indicatorIdentityLog F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ indicatorIdentity_3 F n := by
    unfold indicatorIdentity_3
    rw [← finitePlaceLog_9]
    exact_mod_cast addLePow_103 hn1 hg
  have h8Impl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (indicatorIdentity_3 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrankLeIndicatorIdentity_2 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpowImpl : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := hpowImpl.trans (Real.exp_le_exp.mpr hT)
  have hMulGt_3 : ∀ m, m ≤ n → Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (indicatorIdentityLog F n K)
        (n ^ 5 * logInProof_4 F + indicatorIdentity_3 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hDvdIdentity : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine unitAdapted ?_ ?_
      (hComputable_3 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) hValueNonneg_25 ?_ (hToBlocksEqSym m))
    · unfold indicatorIdentityLog
      rw [← finitePlaceLog_9, ← logInProof_180]
      exact powBoundInProof_529 hm hn1 hg1 hX mixedEmbeddingInProof_2
    · have h1 : (m : ℝ) ^ 5 * logInProof_4 F ≤ (n : ℝ) ^ 5 * logInProof_4 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ indicatorIdentity_3 F n := by
        unfold indicatorIdentity_3
        rw [← finitePlaceLog_9]
        exact_mod_cast powBoundInProof_919 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right hByIdentity_30 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) hDvdIdentity (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (hMulGt_3 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨hValueNonneg_25, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hMulBound_27 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, algebraMapInProof_149⟩ := iffInProof_4 F r s ℓ Λ hP x
    obtain ⟨c', hc', hAlgebraMapEqBy_9⟩ := valueIdentity_31 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c algebraMapInProof_149
    refine ⟨c', hc'.trans hc, fun J => (hAlgebraMapEqBy_9 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr hH2
    nlinarith [mul_le_mul_of_nonneg_right h8Impl h0]

end Arithmetic.AllDegreesForm
