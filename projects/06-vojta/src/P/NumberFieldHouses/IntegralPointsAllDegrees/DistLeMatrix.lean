import P.NumberFieldHouses.IntegralPointsAllDegrees.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNotLe

namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard
open AllDegreesForm

theorem addBoundOneLePow_2 {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : LamCondition_13 cd) (hS : NumberFieldMvPolynomialCondition_68 cp)
    (hA : PrimeMvPolynomialCondition_2) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm F ≤ J → ArithmeticAllDegreesFormCondition_6 F (Fin 5) (Fin 2) 2 1 (primeWittVector_2 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : LamMvPolynomialDataLamData a N Λ G α β lam) (hΛ : Λ ≤ L) (hL1Impl : 1 ≤ L)
    (hEvalGtElim : NumberFieldDenMvPolynomialCofData a N L G h m₀ z)
    (hh : 4 * ((primeWittVector_2 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (hFieldTermLeMul : B * fieldTerm F ≤ 2 * h) : False := by
  have hn0Impl := addBound_85 a N
  have hMulEqBy_12 : 16 * a ≤ primeWittVector_2 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold primeWittVector_2
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ primeWittVector_2 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold primeWittVector_2
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨hJImpl, hunitInProof_8, hAlgebraMapIdentity_8, hca, hγ, hMJ⟩ := addPos_7 (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha hMulEqBy_12 hn0Impl hwk hB0 hD0 hL1Impl hh
  obtain ⟨J, hJdImpl⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← hJdImpl] at hJImpl hAlgebraMapIdentity_8 hMJ hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hJImpl.le
  have hcJ : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ hJImpl.ne'
  have hFieldTermEqBy : B * fieldTerm F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have listHeightLog : 0 ≤ h := by linarith
    rw [hJdImpl]
    nlinarith
  obtain ⟨E₁, hCoeffMemExpBound, hLam_32, hLam_37⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, monicInProof_35, hMonoInProof_4, hMonoInProof_2⟩ := hS a N F G L h m₀ z (hID.toFormSizeCoeffLamData.mono hΛ) hEvalGtElim
  have placeCarrier_2 := hC J hFieldTermEqBy
  have hz : ∀ l, varLocalHeight (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc varLocalHeight (z l) ≤ wt a l * (h + L) := hEvalGtElim.size l
        _ = c * wt a l * J := by rw [← hcJ]; ring
    · have := mul_le_mul_of_nonneg_left (eNNRealLeMul ha l) hc0
      linarith
  have hρ : ∀ i, TotalDegreeCoeffCondition (primeWittVector_2 a N) B J (matrixZMod G m₀ i) ∧ MvPolynomial.eval z (matrixZMod G m₀ i) = 0 :=
    fun i => ⟨⟨(hEvalGtElim.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((hEvalGtElim.rel i).2.1 m) hB0) hAlgebraMapIdentity_8⟩,
      (hEvalGtElim.rel i).2.2⟩
  have hOverBound : ∀ j < 1, (fun _ => algebraMapNeZero a N + 1) j ≤ primeWittVector_2 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * algebraMapNeZero a N) j ∧ (fun _ => c * algebraMapNeZero a N) j + 1 / (primeWittVector_2 a N : ℝ) ≤
        ((fun _ => algebraMapNeZero a N + 1) j : ℕ) * (normFinrank (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨hn0Impl, hEvalGtElim.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact hEvalGtElim.norm
  have hMk : normFinrank (E₁ * E₂) ≤ primeWittVector_2 a N * J := by
    have h1 := finrankFinrankPosLe (E₁ * E₂)
    have h2 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.mulLeAdd_4 E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at hMJ hMonoInProof_4
    linarith
  obtain ⟨p, hp, σ, hu, hkp, hkill⟩ := placeCarrier_2 z (matrixZMod G m₀) (fun _ => 0) (fun _ => algebraMapNeZero a N + 1)
    (fun l => c * wt a l) (fun _ => c * algebraMapNeZero a N) (E₁ * E₂) hz hρ hOverBound (mul_ne_zero hCoeffMemExpBound monicInProof_35) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have algebraMapInProof_152 := hLam_37 p σ hu.1 hkp
  obtain ⟨hSubMemIdeal, h01Impl, hxz, hx0, hm0⟩ := hMonoInProof_2 p σ hu.2
  obtain ⟨Q, hQ1Impl, hAevalEqZero_2, hQmem, hQne⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ hSubMemIdeal algebraMapInProof_152 h01Impl hxz hx0 hm0 fun q => mvPolynomialEqZero_31 σ m₀ z q (hEvalGtElim.rel q).2.2
  apply hQne
  apply hkill Q
  simp only [aevalIdentity_31] at hQmem
  exact pMemSubmoduleSubfield hQ1Impl (qMemSubmoduleDep_9 hc0 hAevalEqZero_2) hQmem

theorem distLeMatrix_13 {cm isAdicCompleteIdeal cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : NumberFieldSubringCondition_5 cm) (hQ : NumberFieldMvPolynomialCondition isAdicCompleteIdeal)
    (hD : LamCondition_13 cd) (hS : NumberFieldMvPolynomialCondition_68 cp) (hA : PrimeMvPolynomialCondition_2) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm F ≤ J → ArithmeticAllDegreesFormCondition_6 F (Fin 5) (Fin 2) 2 1 (primeWittVector_2 a N) B J) {G : (subringInProof_4 F)[X]} {α β : F}
    {lam : subringInProof_4 F} (dataLam : DataImpl a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    AbcStatement.ht t ≤ rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N * (abcStatementLam G α β lam + fieldTerm F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have hMulEqMulLeMul := leAddLeftLe a N
  have hBC : B + 1 ≤ rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N := by
    unfold AllDegreesForm.rangeInProof_3
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (oneBound_11 (F := F))
  have hDenLeH := lamNonneg_2 G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = abcStatementLam G α β lam + cfInProof_2 F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((isAdicCompleteIdeal a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (primeWittVector_2 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hcmImpl : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have hcqImpl : (0 : ℝ) ≤ isAdicCompleteIdeal a N := Nat.cast_nonneg _
  have hL1Impl : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((isAdicCompleteIdeal a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ primeWittVector_2 a N := by exact_mod_cast hMulEqMulLeMul
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ primeWittVector_2 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have hMulEqBy_23 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have hAddEqBy_48 : (isAdicCompleteIdeal a N : ℝ) * ((cm a N : ℝ) * X + cfInProof_2 F) ≤ L := by
    rw [hL]
    have : cfInProof_2 F ≤ X := by linarith
    nlinarith
  have hCX : (rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold AllDegreesForm.rangeInProof_3
    push_cast
    ring
  have hRangeIdentity_24 : (rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N : ℝ) * cfInProof_2 F ≤ rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N * fieldTerm F :=
    mul_le_mul_of_nonneg_left (fieldTermBound F) (Nat.cast_nonneg _)
  have hC0Impl : (0 : ℝ) ≤ rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have hRangeEqMulNonneg : (0 : ℝ) ≤ rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N * abcStatementLam G α β lam := mul_nonneg hC0Impl hDenLeH
  have hbig : 8 * P * L < AbcStatement.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have hRangeIdentity_28 : rangeInProof_3 cm isAdicCompleteIdeal cd cp (fun _ => B) a N * fieldTerm F < AbcStatement.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) dataLam (by rw [hX]) s t hst with
    hsmImpl | ⟨G', α', β', mvPolynomialInProof_1020, s', t', hID, hres, hst', hFinrankIdentity, hinf⟩
  · linarith
  obtain ⟨m₀, z, hEvalGtElim⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) dataLam.a1 dataLam.N2 hID.toFormSizeCoeffLamData hres hst' hinf
  have hMulLeMulOfNonnegRightIdentity_36 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (fieldTermBound F)))
  exact addBoundOneLePow_2 hD hS hA hC dataLam.a1 dataLam.N2 hID hMulEqBy_23 hL1Impl (hEvalGtElim.mono hAddEqBy_48)
    (by rw [← hP]; linarith) (by linarith)

end Arithmetic.IntegralPoints.AllDegrees
