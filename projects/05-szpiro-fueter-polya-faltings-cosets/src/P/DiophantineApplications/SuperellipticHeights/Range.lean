module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum2
public import P.DiophantineApplications.SuperellipticHeights.TowerConst
public import P.DiophantineApplications.SuperellipticHeights.HnormFinrank
public import P.DiophantineApplications.SuperellipticHeights.NumberFieldExistsNatLeMulHeight

@[expose] public section

namespace NatMulToCompTheory

open AbcStatement Corollaries Polynomial

def rangeInProof_70 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem rangeBound_78 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    rangeInProof_70 c d k ≤ rangeInProof_70 c' d k := by
  unfold rangeInProof_70
  gcongr with j
  exact h j

private theorem rangeEqRec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computableRange_5 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (rangeInProof_70 c) := by
  have aevalEqEvalEval : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have hstepImpl : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) hstepImpl
  show Computable fun p : ℕ × ℕ => rangeInProof_70 c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) aevalEqEvalEval.to_comp).of_eq fun p => ?_
  simp only [rangeInProof_70, rangeEqRec]

section Proof

open NumberField IsDedekindDomain Module Corollaries.NumberFieldPolynomialCondition_8

private theorem rangeIdentity_261 (c : ℕ → ℕ) (d k : ℕ) :
    (rangeInProof_70 c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * towerConstImpl d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [rangeInProof_70, towerConstImpl]
  push_cast
  ring

theorem rangeInProof_75 {c : ℕ → ℕ} (hc : MaxCondition_29 c) :
    MaxCondition_13 (rangeInProof_70 c) := by
  classical
  intro d k hk F _ _ hd f hfm hfkImpl hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := rangeNatDegree_4 f with hPInProof_3
  set Q := 1 + H + Real.log |(discr F : ℝ)| + logIdeal_2 S with hQEqAdd
  set clsInProof_21 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with hValueNonneg_126
  set K : ℝ := 10 + 5 * towerConstImpl d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  have hValueNonneg_26 := logNonneg F
  have algebraMapInProof_146 := logIdealNonneg S
  have hQ1Impl : 1 ≤ Q := by linarith
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have hSumNonnegIdentity_30 : 0 ≤ clsInProof_21 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have htow : 0 ≤ towerConstImpl d k := by
    simp only [towerConstImpl]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [rangeIdentity_261]
  change ht x ≤ (1 + clsInProof_21) * K * Q
  have hAevalIdentity_37 : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      logBound_60 (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + clsInProof_21) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, hAlgebraMapEqBy_2, hPrimrec_16⟩ :=
    algebraMapEqFinrank_6 numberFieldExistsNatLeMulHeight hfm (by omega) hQ1Impl (by linarith) hAevalIdentity_37
  rw [hd, hfkImpl] at hAlgebraMapEqBy_2 hPrimrec_16
  set p := f.map (algebraMap F L) with hSpanIdentity
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hpmImpl : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := isIntegralInProof_4 hpmImpl hp hr₁
  have hi₂ := isIntegralInProof_4 hpmImpl hp hr₂
  have hi₃ := isIntegralInProof_4 hpmImpl hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have hSquarefreeIdentity_2 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (hSquarefreeIdentity_2 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (hSquarefreeIdentity_2 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (hSquarefreeIdentity_2 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have hFilterGtMvPolynomial : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (logBound_60 hfm (hFilterGtMvPolynomial he)).trans hAevalIdentity_37
  have hderImpl : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (hFilterGtMvPolynomial he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with hAddIdentity_8
  have hValueNonneg : δ ≠ 0 := by
    simp only [hAddIdentity_8, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨hderImpl hr₁, hderImpl hr₂⟩, hderImpl hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := heightOneSpectrum_11 L S ∪ heightOneSpectrum δ with hTdef
  have hTBound_4 : ∀ v ∉ T, v.valuation L δ = 1 := fun v hvImpl => by
    by_contra hNeInProof
    exact hvImpl (Finset.mem_union_right _ ((valuationIff_6 hValueNonneg).2 hNeInProof))
  set X₀ := algebraMap F L x
  have hNormLeT : ValuationCondition_5 T X₀ :=
    valuationCondition_22 (ValuationCondition_5.valuationConditionAlgebraMap_2 hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [hSpanIdentity, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := valuationCondition_24 hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ hNormLeT hTBound_4 hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with hPdef
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [hPdef] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, addBoundCls⟩ := hnormFinrank L T 2 P (by norm_num) hP0 hPow
  have hPdimT : ValuationCondition_5 T P := fun v hvImpl => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (hNormLeT v hvImpl) (valuationLeOne_4 v he))
    rw [hPdef, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have logInProof_158 : ValuationCondition_5 T (a * β) := by
    refine ValuationCondition_5.placeSucc (n := 2) two_pos fun v hvImpl => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (valuationLeOne_4 v haI) (hPdimT v hvImpl)
  have hPolynomialIdentity_6 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ hNormLeT
    logInProof_158 (by rw [← hPdef, hPa]; ring)
  rw [algebraMapIdentity_10] at hPolynomialIdentity_6
  have hLogIdealEqBy_2 : ht a ≤ logIdeal_2 T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := addBoundCls
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hEvalIdentity_78 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := algebraMapLeAdd hfkImpl (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right hk0Impl hQ1Impl
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) hQ1Impl
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, hAevalIdentity_37]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [subLeLog a b, hte ha, hte hb, hl2Impl, hQ1Impl]
  have hMinLeRightIdentity : ht δ ≤ K₁ * Q := by
    have m₁ := mulLeAdd_2 (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := mulLeAdd_2 (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := mulLeAdd_2 (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := mulLeAdd_2 ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have hMaxEqLeTrans := mulLeAdd_2 (e₁ - e₂) (e₁ - e₃)
    have d₁ := hEvalIdentity_78 hr₁
    have d₂ := hEvalIdentity_78 hr₂
    have d₃ := hEvalIdentity_78 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have hMulEqPow_7 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, hMaxEqLeTrans, d₁, d₂, d₃, s₁, s₂, s₃, hMulEqPow_7]
  have hEqInProof_35 : logIdeal_2 T ≤ logIdeal_2 S + 2 * ht δ :=
    (logIdealBound _ _).trans
      (add_le_add (logIdealBound_2 S) (logIdealLeMul δ))
  have hCastNeZeroDistinct_2 := logNonneg L
  have hT0Impl := logIdealNonneg T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + logIdeal_2 T := by
    linarith [valueNonneg_2 a, valueNonneg_2 e₁, valueNonneg_2 e₂, valueNonneg_2 e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + logIdeal_2 T ≤
      K * Q := by
    have hKQ : K * Q = 10 * Q + 5 * (towerConstImpl d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, hLogIdealEqBy_2, hPrimrec_16, hEqInProof_35, hMinLeRightIdentity, hQEqAdd, hH0, hValueNonneg_26, hQ1Impl, hKQ]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ clsInProof_21 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        logIdeal_2 T) := hPolynomialIdentity_6
    _ ≤ clsInProof_21 * (K * Q) := mul_le_mul hc' hB hB0 hSumNonnegIdentity_30
    _ ≤ (1 + clsInProof_21) * K * Q := by
      have : (1 + clsInProof_21) * K * Q = clsInProof_21 * (K * Q) + K * Q := by ring
      have hMulEqMulNonneg_29 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end NatMulToCompTheory
