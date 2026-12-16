import P.FaltingsHeightBounds.SemiabelianReduction.DualCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace slopeSharp

theorem algebraMapIff_12 {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem inLogLatticeGtKaehlerDifferential {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    InLogLattice O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end slopeSharp

theorem dualCondition_4 : DualCondition_6 := by
  intro C computableCondition_150 hMem argumentInProof_20 argumentInProof_15 formHeightImpl hLog hRootHzero_2 hHnpos_2 hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have haaImpl : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, univErase_21⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := univErase_21 ▸ div_pos hδ hg'
  have hLeCeilIdentity : (g : ℝ) * ε = δ := by rw [univErase_21]; field_simp
  obtain ⟨MatrixConditionCondition, arithmeticSubmoduleMatrix_87, hAlternatingMap⟩ := argumentInProof_15 ε hε
  obtain ⟨d, vecMulVecInProof_2⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [vecMulVecInProof_2]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, denInProof_12⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [denInProof_12, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, hBdefImpl⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * MatrixConditionCondition) :=
    ⟨_, rfl⟩
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have hk1Impl : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk0Impl : k ≠ 0 := by rintro rfl; norm_num at hk1Impl
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have hKLePow : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [hTdef]; linarith
  set t : ℕ := 2 ^ k with htdef
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, hgood⟩ := hPow K t g ht
  obtain ⟨S, hS, hLogIdentity_10⟩ := hHnpos_2 K (2 * (16 * t - 1)) (by omega)
  have hZModDistinct_3 : ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w := fun w hw =>
    hgood w fun hm => hS w hw (slopeSharp.algebraMapIff_12 w.asIdeal w.isPrime hk0Impl hm)
  obtain ⟨-, m0, -, -⟩ := hMem K A
  obtain ⟨m, hmxImpl, hmcImpl, hFormHeightFunctionField⟩ := formHeightImpl K A.functionField A.dim t x y
    (fun j => (m0.coord j : A.functionField)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (2 * (MatrixConditionCondition * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have normAddLe : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (MatrixConditionCondition * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos arithmeticSubmoduleMatrix_87 (Real.rpow_pos_of_pos normAddLe _))
  have hV : 0 < V := hVdef ▸ pow_pos hbase _
  have hVeqImpl : (2 * ENNReal.ofReal (MatrixConditionCondition * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [hVdef, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have hExpBound_8 : ∀ s, m.eNNReal s ≤ ENNReal.ofReal V := by
    intro s
    rw [← hVeqImpl]
    refine (hFormHeightFunctionField s).2.trans ?_
    gcongr
    exact hAlternatingMap t ht
  have hreg : m.Regular := fun s =>
    ⟨(hFormHeightFunctionField s).1, lt_of_le_of_lt (hExpBound_8 s) ENNReal.ofReal_lt_top⟩
  have differentiableOnEqExp : ∀ O : ValuationSubring A.functionField,
      InLogLattice O 1 (m.algebraMapCoeff K A.functionField) := by
    intro O
    simp only [TopFormModel.algebraMapCoeff, Algebra.algebraMap_self_apply, hmxImpl, hmcImpl]
    exact slopeSharp.inLogLatticeGtKaehlerDifferential O _ _ fun i =>
      hLog K A.functionField O t (x i) (y i) (hgen.1 i)
  have hab := hRootHzero_2 K A.functionField A.dim m V hV hExpBound_8 differentiableOnEqExp
  obtain ⟨h, hh, hValuation⟩ := argumentInProof_20 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [vecMulVecInProof_2]; exact_mod_cast hab
  have hlowImpl : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have hNeInProof : (normLeEval m).Nonempty := ⟨_, computableCondition_150 0 K A S hZModDistinct_3 m hreg⟩
  have hst : h ≤ sInfInProof_2 m := le_csInf hNeInProof fun H hH => hValuation H hH
  refine ⟨A, S, m, hdim, hZModDistinct_3, hreg, ?_⟩
  rw [← vecMulVecInProof_2, ← denInProof_12]
  rw [← vecMulVecInProof_2] at hLogIdentity_10
  set subringMvPolynomial := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with hAddIdentity_10
  have hSumNonnegIdentity_7 : 0 ≤ subringMvPolynomial := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hLogIdentity_184 : Real.log t = T := by
    rw [hTdef, htdef, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) normAddLe.ne', hLogIdentity_184]
  have hLogIdentity_34 : Real.log V = g * (Real.log (2 * MatrixConditionCondition) + (ε - 1) * T) := by
    rw [hVdef, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos arithmeticSubmoduleMatrix_87
      (Real.rpow_pos_of_pos normAddLe _))), Real.log_mul arithmeticSubmoduleMatrix_87.ne' (Real.rpow_pos_of_pos normAddLe _).ne',
      Real.log_rpow normAddLe, hLogIdentity_184, Real.log_mul two_ne_zero arithmeticSubmoduleMatrix_87.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * MatrixConditionCondition) := by
    rw [hLogIdentity_34]
    linear_combination (-T) * hAddIdentity_8 + (-T / 2) * hLeCeilIdentity
  have hClosedBallMembership : 0 ≤ (subringMvPolynomial + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : subringMvPolynomial / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (subringMvPolynomial + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((subringMvPolynomial + D) / d) ≤ a' * ((subringMvPolynomial + D) / d) := mul_le_mul_of_nonneg_right haaImpl hClosedBallMembership
  have h2 : a' * ((subringMvPolynomial + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * MatrixConditionCondition) := by
    rw [hBdefImpl]; ring
  linarith

end Arithmetic.AbelianHeights.Semiabelian
