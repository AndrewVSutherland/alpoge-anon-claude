import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm2
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold
import P.AbcPolynomialMethod.TowerConstants.MulLeAbcStatement

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace SlopeTwoWithCondition

theorem cardBound_289 (r : ℕ) : Fintype.card (FrameTopSideSideData r) ≤ Fintype.card (IhCases r) := by
  simp only [IhCases, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem coeffLeCard (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1 := by
  simp only [existsSubalgebraAlgebraicIndependent, symbolInProof]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem cardBound_215 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (IhCases r) ≤ numberFieldAbcStatement r := by
  have hq := coeffLeCard r hr
  have h6Impl : (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 2 ≤ numberFieldAbcStatement r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (IhCases r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [IhCases, FrameTopSideSideData, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem powLePowRightOneLePowLe (r : ℕ) (hr : 1 ≤ r) : 3 ≤ numberFieldAbcStatement r := by
  have hq := coeffLeCard r hr
  have h1 : (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 1 ≤ numberFieldAbcStatement r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem normFinrankLeMul {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrCondition x θ a b) :
    normFinrank (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (BinaryForms.arithmeticAllDegreesForm_7 F (a * b * (a + b)) 1).2
  have h2 := (BinaryForms.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
  have h3 := (BinaryForms.arithmeticAllDegreesForm_7 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem valueNonneg_50 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrCondition x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem cellEqAdd (t : ℕ) : ((cellInProof t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [cellInProof]

theorem powBoundInProof_1004 (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((cellInProof t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((cellInProof t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((cellInProof t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((cellInProof t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [cellEqAdd] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact ht1Impl
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have e4 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, e4]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have hl2Impl : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans hl2Impl hX
  have hcXImpl : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have realInProof_58 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hNsImpl : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have hBaseChangeIdentity_2 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have k1Impl := mul_nonneg ha hH
  have k2Impl := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have k3 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem symbolIdentity_5 (p : ℕ) [Fact p.Prime] {r : ℕ} (f : FrameTopSideSideData r) :
    symbol p 2 f.computableGt = ![symbol p 2 (X (.inl 0) : MvPolynomial (IhCases r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (IhCases r) ℤ) + symbol p 2 (X (.inl 1))] f.fieldIdentity ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (IhCases r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.fieldIdentity := by
  simp only [FrameTopSideSideData.computableGt, FrameTopSideSideData.snd]
  generalize f.fieldIdentity = j
  fin_cases j <;> simp [symbol]

theorem subfieldIdentity_43 (hEqInProof_34 : PrimeMvPolynomialCondition_9) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p))
    (z : ι → WittVectorSubfieldCarrier p) (i j : ι) :
    ev (PrimeFieldClosure p) (fun _ : ι => 2) z (natDegreeLtDerivative B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      natDegreeLtDerivative B A (z i) (z j) := by
  have hvImpl := (hEqInProof_34 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (PrimeFieldClosure p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using hvImpl (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (PrimeFieldClosure p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using hvImpl (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (x y : ExpSymSubmoduleValuationSubringData p 2 ι),
      ev (PrimeFieldClosure p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (PrimeFieldClosure p) (fun _ : ι => 2) z x, ev (PrimeFieldClosure p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (PrimeFieldClosure p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (PrimeFieldClosure p) (fun _ : ι => 2) z x, ev (PrimeFieldClosure p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [natDegreeLtDerivative, addZeroUnfold, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end SlopeTwoWithCondition

open SlopeTwoWithCondition in
theorem hbaseHcert : SlopeTwoWithCondition := by
  intro hEqInProof_34 hbase hcov hcert E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ cellInProof t := by simp only [cellInProof]; omega
  have subgroupInProof_124 : 3 ≤ numberFieldAbcStatement (cellInProof t) := powLePowRightOneLePowLe _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := abcStatementNonneg x
  have hL := valueNonneg_11 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((cellInProof_3 C t : ℕ) : ℝ) =
      (C (numberFieldAbcStatement (cellInProof t)) (numberFieldAbcStatement (cellInProof t)) : ℝ) + 40 * ((cellInProof t : ℕ) : ℝ) ^ 2 := by
    simp [cellInProof_3]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := powBoundInProof_1004 t (AbcStatement.ht x) (AbcStatement.logarithmicRadical x) (cfInProof F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have hflatImpl : logFinrank_4 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F) := by
    simp only [logFinrank_4]; norm_num
  have hflat0 : 0 ≤ logFinrank_4 2 F := by rw [hflatImpl]; positivity
  obtain ⟨c, continuousInProof_100, hcz, hadm⟩ := hcov F x _ a b (cellInProof t) hr hb (by rw [hflatImpl]; linarith) h2 h3
  have hValuePos_26 := valueNonneg_50 hb
  obtain ⟨p, hp, σ, u, hu, hCardIdentity_15, hKpImpl, logHeightLeFinrank⟩ := hC _ subgroupInProof_124 F (IhCases (cellInProof t)) (FrameTopSideSideData (cellInProof t)) (FrameTopSideSideData (cellInProof t))
    (Fin 6 → Fin (existsSubalgebraAlgebraicIndependent (cellInProof t) * symbolInProof (cellInProof t) + 1)) _ c (a * b * (a + b))
    (cardBound_215 _ (by omega)) (le_trans (cardBound_289 _) (cardBound_215 _ (by omega)))
    (le_trans (cardBound_289 _) (cardBound_215 _ (by omega)))
    (by simp [Fintype.card_fun, numberFieldAbcStatement]) le_rfl hb.eq.2
    (by
      rw [continuousInProof_100]
      have hK : (3 : ℝ) ≤ numberFieldAbcStatement (cellInProof t) := by exact_mod_cast subgroupInProof_124
      nlinarith [normFinrankLeMul hb])
    (by rw [continuousInProof_100]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, hExpBound_9, hframe, hnz⟩ := hcert p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul hCardIdentity_15
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : FrameTopSideSideData (cellInProof t), natDegreeLtDerivative (B i f.fieldIdentity) (A i f.fieldIdentity) (symbol p 2 f.computableGt) (symbol p 2 f.snd) =
      natDegreeLtDerivative (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (IhCases (cellInProof t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := symbolIdentity_5 p f
    rw [e1, e2]
    exact hframe _ _ _ i f.fieldIdentity
  have hzeroImpl := logHeightLeFinrank _ (hadm p hKpImpl (B i) (A i) _ (fun v => hExpBound_9 i v) hP)
  rw [map_pow, subfieldIdentity_43 hEqInProof_34] at hzeroImpl
  exact hi (pow_eq_zero_iff (by simp [existsSubalgebraAlgebraicIndependent]; omega) |>.mp hzeroImpl)

end Arithmetic.Flat.SlopeTwoReduction
