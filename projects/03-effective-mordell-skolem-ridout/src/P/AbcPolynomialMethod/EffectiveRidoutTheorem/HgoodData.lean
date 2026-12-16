module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.CastNeZeroOut

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem dataInProof_10 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousSquarefreeCondition d F) (hd : 3 ≤ d) :
    DataImpl 1 1 d F where
  pos := one_pos
  le := le_rfl
  isRelPrimeBind := Nat.coprime_one_left 1
  factorialBound := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  squarefreePull := hF.2
  adjoinMembership_2 := Or.inl ⟨rfl, rfl⟩

theorem oneIdentity_230 : arithmeticRoth_51 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [arithmeticRoth_51]

theorem algMemSubmoduleDep (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : WittDerivationOperator.submoduleBinaryPolynomial p) (hQ : WittDerivationOperator.CoeffIsWeightedHomogeneousCondition p a b E Q) :
    WittDerivationOperator.supIdentity p a b Q ∈ submoduleDep_2 p notAlgebraicIndependent (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_51 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (WittDerivationOperator.supIdentity p a b Q).IsWeightedHomogeneous (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v)
      ((E : ℝ) / p) := by
    rw [WittDerivationOperator.supIdentity, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine WittDerivationOperator.sumMemIsWeightedHomogeneous_2 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (WittDerivationOperator.isWeightedHomogeneousGtMul a b _ (hQ j).1).mul ((WittDerivationOperator.isWeightedHomogeneousGtAdd_2 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact depIffSupport_2.2 fun m hm => hh (mem_support_iff.1 hm)

theorem grpOverEqAlg (p : ℕ) [Fact p.Prime] :
    grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) = X (WittDerivationOperator.comapIffValuation 1 0) ^ p := by
  rw [grpOver, aeval_X]
  simp only [aevalIdentity, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show arithmeticRoth_2 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem grpOverMemSubmoduleDep_21 (p : ℕ) [Fact p.Prime] (K : ℕ) :
    grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K ∈ submoduleDep_2 p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (ResidueGeometry.PrimeFieldClosure p)
    (fun v : elimInr (arithmeticRoth_2 2) => (1 : Fin 2 → ℝ) v.1.1 * natDegreeBound p v) (WittDerivationOperator.comapIffValuation 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (WittDerivationOperator.comapIffValuation 1 0).1.1 * natDegreeBound p (WittDerivationOperator.comapIffValuation 1 0))) = (K : ℝ) := by
    have hd : natDegreeBound p (WittDerivationOperator.comapIffValuation 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [grpOverEqAlg]
  exact depIffSupport_2.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeffMemDep_10 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (idealMvPowerSeries K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ idealDep_2 p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : elimInr (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : elimInr (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : elimInr (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * natDegreeBound p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : elimInr (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * natDegreeBound p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * natDegreeBound p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * natDegreeBound p v₁) =
        (ν : ℝ) := by
      have h0 : natDegreeBound p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : natDegreeBound p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact depIffSupport_3.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, depEqCoeff, depEqCoeff]

theorem hgoodData (h2 : WittDerivationOperator.PrimeZModCondition_18) (hS : WittDerivationOperator.PrimeMvPolynomialCondition_33) (hD : WittDerivationOperator.PrimeMvPolynomialCondition_19) (hE : WittDerivationOperator.PrimeSupIdentityCondition) (h3 : WittDerivationOperator.PrimeMvPolynomialCondition_18)
    (hZImpl : WittDerivationOperator.PrimeEvalIdentityCondition) : PrimeMvPolynomialCondition_43 := by
  intro p _ d ν F x y hF hd hν hp hgood hxy
  have hΦ : DataImpl 1 1 d F := dataInProof_10 hF hd
  have hPBound : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ hgood hPBound
  obtain ⟨Q, E, T, hT, hEqInProof_35, hiso, hEb, hind, hNeInProof⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ hgood hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ hgood hν hp hT hEqInProof_35 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ hgood hPBound hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, WittDerivationOperator.supIdentity p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have hEImpl : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at hEb
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at hEb
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [oneIdentity_230] at h
  · have hq := algMemSubmoduleDep p 1 1 E Q hiso
    rw [oneIdentity_230] at hq
    exact mulMemDep_3 (grpOverMemSubmoduleDep_21 p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K' * WittDerivationOperator.supIdentity p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (wittVectorSubfield_2 p 2 F).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_2 p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeffMemDep_10 p (wittVectorSubfield_2 p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have hEqInProof_34 : grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) = WittDerivationOperator.supIdentity p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [grpOverEqAlg, WittDerivationOperator.supIdentity, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (WittDerivationOperator.comapIffValuation 1 0) ^ p = WittDerivationOperator.lo p (X 1 ^ p)
      rw [map_pow, WittDerivationOperator.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [hEqInProof_34, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) hNeInProof
    show WittDerivationOperator.evalIdentity_38 p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [hZImpl]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p y).1 h)

end Arithmetic.Roth
