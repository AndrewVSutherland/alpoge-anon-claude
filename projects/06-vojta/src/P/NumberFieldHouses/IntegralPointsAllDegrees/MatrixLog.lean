import P.NumberFieldHouses.IntegralPointsAllDegrees.HdiscLogNonneg
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankFinrankPos
import P.NumberFieldHouses.EffectiveCurveHeights.FactorialBound
import P.NumberFieldHouses.IntegralPointsAllDegrees.ZMemRange
import P.NumberFieldHouses.IntegralPointsAllDegrees.LangCondition
import P.NumberFieldHouses.IntegralPointsAllDegrees.RegularCondition
import P.NumberFieldHouses.IntegralPointsAllDegrees.RelSize

noncomputable section
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial ArithmeticProofFramework IsDedekindDomain
open D (aevalIdentity_25)
open modularFormCard (varLocalHeight)
open AllDegreesForm (cfInProof_2 normFinrank ArithmeticAllDegreesFormCondition_6 oneBound_11 finrankFinrankPosLe pMemSubmoduleSubfield valueNonneg_11)

theorem powBoundInProof_1656 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ primeWittVector_2 a N := by
  unfold primeWittVector_2
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem abcStatementBound_16 {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    AbcStatement.ht t ≤ AbcStatement.ht (t + j) + cfInProof_2 F := by
  have h₁ := RegularCondition_4.addLeLog_2 (t + j) (-(j : F))
  have h₂ : AbcStatement.ht (-(j : F)) = AbcStatement.ht (j : F) := by unfold AbcStatement.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold cfInProof_2
  linarith [RegularCondition_4.logBound_10 (F := F) j, valueNonneg_11 F]

theorem leRflPowBound (hE : PrimeMvPolynomialCondition_2) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → ArithmeticAllDegreesFormCondition_6 F (Fin 5) (Fin 2) 2 1 (primeWittVector_2 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {matrixSubmoduleZMod : (𝓞 F)[X][X]} {x y w u1 primrecGtUnpair m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (realInProof_47 : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (hTLeH : T ≤ h)
    (hAlgebraMapIdentity_8 : (pImpl a N : ℝ) + 1 ≤ B ^ 2) (topInProof_63 : B ≤ (primeWittVector_2 a N : ℝ)) (hMulLeB_3 : 20 * μ ≤ B) (hABound_4 : (a : ℝ) ≤ μ)
    (mvPolynomialBound_2 : varLocalHeight x ≤ h + Λ) (subIsSymm : varLocalHeight y ≤ a * (h + 3 * Λ))
    (equivPerm : 2 * N * varLocalHeight w ≤ h + Λ) (mulVecZeroLie : varLocalHeight u1 ≤ h + Λ) (cardPosEquivFinOfCardEq : varLocalHeight primrecGtUnpair ≤ h + Λ)
    (hSubLeNormFinrank : h - 1 ≤ normFinrank x)
    (hρ : ∀ q, (matrixZMod a N matrixSubmoduleZMod m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, varLocalHeight ((matrixZMod a N matrixSubmoduleZMod m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, primrecGtUnpair] (matrixZMod a N matrixSubmoduleZMod m0 q) = 0)
    (hx0 : x ≠ 0) (hM0Impl : M ≠ 0) (sM : varLocalHeight M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)), IsUnit (σ M) → N < p →
      ValuationCondition a N l p (matrixSubmoduleZMod.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, primrecGtUnpair] i)) : False := by
  obtain ⟨k₁, -, -, -, -, hJumpEqJumpLift, hJumpEqJumpLift_3, -⟩ := addLeMax_16 ha hN le_rfl
  have k₄ := powBoundInProof_1656 ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hValuationEqBy_32 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have formHeightInProof_9 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have hJImpl : 0 < 10 * μ * h := by positivity
  have hMulIdentity_92 : h ≤ 10 * μ * h := by linarith
  have hCastNonnegIdentity := addBound_99 realInProof_47 n₃ (Nat.cast_nonneg (pImpl a N)) hAlgebraMapIdentity_8 le_rfl hμ1 (hMulLeB_3.trans topInProof_63)
    ((one_mul _).trans_le hSubLeNormFinrank)
  rw [one_mul] at hCastNonnegIdentity
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have inlInProof_57 : 0 ≤ τ := by positivity
  have hMulEqDivMulCancel : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ hJImpl.ne'
  have hMulEqBy_85 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← hMulEqDivMulCancel]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, hMulEqDivMulCancel, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc inlInProof_57).trans hMulEqBy_85⟩
  have hMk : varLocalHeight M ≤ (primeWittVector_2 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (primeWittVector_2 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul topInProof_63 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, hPDvdM, hkp, hvan⟩ := hC (10 * μ * h) (hTLeH.trans hMulIdentity_92) ![x, y, w, u1, primrecGtUnpair] (matrixZMod a N matrixSubmoduleZMod m0) (fun _ => 0)
    (fun _ => pImpl a N + 1) (fun i => τ * wt a N i) (fun _ => pImpl a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (varLocalHeight x) hμ1 (by linarith)
      · exact hsize a (varLocalHeight y) hABound_4 subIsSymm
      · refine hsize (1 / (2 * N)) (varLocalHeight w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (varLocalHeight u1) hμ1 (by linarith)
      · exact hsize 1 (varLocalHeight primrecGtUnpair) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (hJumpEqJumpLift.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans hMulIdentity_92)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact hCastNonnegIdentity⟩) hM0Impl ((finrankFinrankPosLe M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, hNeInProof⟩ := hE a N l p hkp _ _ _ (hp p σ hPDvdM (lt_of_le_of_lt (hJumpEqJumpLift_3.trans k₄) hkp))
  simp only [keyMvPolynomial_3 a N _ _ σ matrixSubmoduleZMod m0] at h₃
  exact hNeInProof (hvan P (pMemSubmoduleSubfield h₁ (mul_comm τ (pImpl a N : ℝ) ▸ D.qMemSubmoduleDep_9 inlInProof_57 h₂) h₃))

theorem matrixLog_10 (hM : ModelInProof) (hE : PrimeMvPolynomialCondition_2) : PolyIsHomogeneousCondition := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst hvImpl
  obtain ⟨Y, hY⟩ : ∃ Y, Y = matrixInProof_188 G + Real.log (l + 1) + cfInProof_2 F + logIdeal_11 S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, hMatrixBound_2, hNatDegreeLeN_3, hBd, hBN, hAlgebraMapIdentity_8, -, hMulLeB_3⟩ := factorialBound_7 ha hN le_rfl
  have topInProof_63 : algebraMapIdentity a N 1 ≤ (primeWittVector_2 a N : ℝ) := by unfold algebraMapIdentity; exact_mod_cast powBoundInProof_1656 ha hN
  simp only [Nat.cast_one, mul_one] at hMatrixBound_2 hBd
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hABound_4 : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ matrixInProof_188 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := oneBound_11 (F := F)
  have y₄ : 0 ≤ logIdeal_11 S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨matrixSubmoduleZMod, j, s', hsh, hDi, hHbd, hbdImpl, hptImpl, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, primrecGtUnpair, m0, hx, hx0, hw0, hm0, hrootsInProof_8, mvPolynomialBound_2, equivPerm, mulVecZeroLie, cardPosEquivFinOfCardEq, smImpl, hSubLeNormFinrank⟩ :=
    finrankFinrankPos_17 (2 * N) F S (t + j) Y (by omega) hφ
      (fun v hvSImpl => (Valuation.map_add _ _ _).trans (max_le (hvImpl v hvSImpl) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := abcStatementBound_16 t hj
  have oneLeExpExp := fun Λ h₁ h₂ => abcStatementLePow factorialInProof_134 langCondition_4 ha hN hsh (Λ := Λ) h₁ h₂ hDi.ne (t := t + j)
  have hordImpl := fun Λ L h₁ => leTransLogNonneg a N F matrixSubmoduleZMod s' (t + j) x w u1 primrecGtUnpair m0 Λ L ha hN hsh h₁ hptImpl hx hrootsInProof_8
  have hgood := fun z Λ L => hdiscLogNonneg a N 0 F matrixSubmoduleZMod m0 z Λ L hsh hDi hHbd
  generalize AbcStatement.ht (t + j) = h at mvPolynomialBound_2 equivPerm mulVecZeroLie cardPosEquivFinOfCardEq hSubLeNormFinrank hsub oneLeExpExp
  generalize ((max a 1 : ℕ) : ℝ) = μ at hMulLeB_3 hABound_4
  generalize algebraMapIdentity a N 1 = B at hlt hB0 hMatrixBound_2 hNatDegreeLeN_3 hBd hBN hAlgebraMapIdentity_8 topInProof_63 hMulLeB_3 hbdImpl hgood hordImpl oneLeExpExp
  have hB : 100 ≤ B := by linarith
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, hSummableIdentity, hValueNeZero_33⟩ := mulLePow_82 hB hHahnSeriesIdentity hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have hTLeH : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have hlam : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 hMatrixBound_2) (by linarith)).trans n₁
  have hbd' : Bd matrixSubmoduleZMod (B ^ 3 * Y) := fun i j =>
    (hbdImpl i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hPowEqLeMulOfOneLeLeft_6 : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ hSummableIdentity hValueNeZero_33 hlam hbd' hPowEqLeMulOfOneLeLeft_6
  have realInProof_47 : 1 ≤ Λ := by linarith
  have hdisc : (idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := oneLeExpExp Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right hNatDegreeLeN_3 (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at equivPerm
  have hAddIdentity_364 : varLocalHeight x ≤ h + Λ := by linarith
  have hTopIdentity_5 : 2 * N * varLocalHeight w ≤ h + Λ := by push_cast at hlam; linarith
  obtain ⟨y, subIsSymm, hρ⟩ := hordImpl Λ (h + Λ) hbd' hAddIdentity_364 hTopIdentity_5 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, hM0Impl, sM, hp⟩ := hgood ![x, y, w, u1, primrecGtUnpair] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) hAddIdentity_364 hTopIdentity_5 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact leRflPowBound hE hC ha hN hB realInProof_47 n₃ n₄ hTLeH hAlgebraMapIdentity_8 topInProof_63 hMulLeB_3 hABound_4 hAddIdentity_364 (by linarith) hTopIdentity_5
    (by linarith) (by linarith) hSubLeNormFinrank
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 hM0Impl (by linarith) hp

end Arithmetic.IntegralPoints.AllDegrees
