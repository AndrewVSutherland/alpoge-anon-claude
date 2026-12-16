module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem isWeightedHomogeneousArithmetic_3 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ d) :
    (castRingHomInProof p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [castRingHomInProof, coeff_map, h0, map_zero]

theorem isWeightedHomogeneousArithmetic (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (mvPolynomialInProof_15 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic.Roth.wt]
  rw [mvPolynomialInProof_15, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem polynomialInProof_91 {a b E w : ℕ} {g : intermediateFieldFrame p} {f : submoduleBinaryPolynomial p}
    (hg : g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) (hf : CoeffIsWeightedHomogeneousCondition p a b E f) :
    CoeffIsWeightedHomogeneousCondition p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem valueEqZero_1353 {a b E : ℕ} (ha : 0 < a) {f : submoduleBinaryPolynomial p} (hf : CoeffIsWeightedHomogeneousCondition p a b E f) (hE : E < a) :
    sumPolynomialInProof p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : intermediateFieldFrame p, pderiv 0 q = 0 → sumPolynomialInProof p b (Polynomial.C q) = 0 := by
    intro q hq0Impl
    rw [sumPolynomialInProof, Polynomial.sum_C_index (by simp), hq0Impl, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem succIterateSuccApply_3 (hN : PrimeNatDegreeCondition) {a b E : ℕ} {f : submoduleBinaryPolynomial p} (hf : CoeffIsWeightedHomogeneousCondition p a b E f) (k : ℕ) :
    CoeffIsWeightedHomogeneousCondition p a b (E - k * a) ((sumPolynomialInProof p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem natDegreeBound_30 (hN : PrimeNatDegreeCondition) (b : ℕ) (f : submoduleBinaryPolynomial p) (k : ℕ) :
    ((sumPolynomialInProof p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem succIterateSuccApply_6 (hI : PrimeCondition_21) {a b r : ℕ} {h : intermediateFieldFrame p} {om Q : submoduleBinaryPolynomial p} (hom : PolynomialIsWeightedHomogeneous p a b h om)
    (hQ : IsWeightedHomogeneousArithmetic p a b h om r Q) (k : ℕ) : IsWeightedHomogeneousArithmetic p a b h om (r - k) ((sumPolynomialInProof p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem evalIdentity_483 (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : intermediateFieldAlgebraicClosure p)) (castRingHomInProof p Φ) = ((eval x Φ : ℤ) : intermediateFieldAlgebraicClosure p) := by
  rw [castRingHomInProof, eval_map]
  have := eval₂_comp_left (Int.castRingHom (intermediateFieldAlgebraicClosure p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem hgoodPos (dvdMulOfDvdRight : MvPolynomialDataCondition_2) (isWeightedHomogeneous_44 : NumberFieldDepthCountPminData) (isWeightedHomogeneous_51 : PrimeZModCondition_33) (isWeightedHomogeneous_49 : PrimeNatDegreeCondition_5)
    (primeCondition_30 : PrimeCondition_28) (primeCondition_29 : PrimeCondition_21) (isWeightedHomogeneous_48 : PrimePolynomialCondition_2) (isWeightedHomogeneous_52 : PrimeCoprimeCondition_6) (isWeightedHomogeneous_35 : PrimeNatDegreeCondition)
    (isWeightedHomogeneous_47 : PrimeMvPolynomialCondition_37) (isWeightedHomogeneous_53 : PrimeCoprimeCondition_4) (isWeightedHomogeneous_54 : PrimeMvPolynomialCondition_40) (isWeightedHomogeneous_42 : PrimeEvalIdentityCondition) (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) : PrimeZModCondition_18 := by
  intro p _ a b δ ν l m Φ x hΦ hgood hν hPBound hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := dvdMulOfDvdRight a b δ Φ hΦ
  have integerInProof_21 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hbpImpl : b < p := by have := hΦ.factorialBound; omega
  have hMulEqLtOfLeOfLt : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.factorialBound; omega) hdvd) integerInProof_21
  have hMulNeZeroIffIdentity : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have mvPowerSeriesConstantCoeff_4 : castRingHomInProof p Φ ≠ 0 := hgood.1.ne_zero
  obtain ⟨T, E, hPowEqFieldSimp_2, hcountImpl, hHcell_2⟩ := isWeightedHomogeneous_44 a b δ ν p ha hΦ.le hΦ.isRelPrimeBind hΦ.factorialBound hdvd hν hPBound
  obtain ⟨Q₁, hQ₁, hCells_13, hNatDegreeIdentity_5, hPullEqIndep⟩ :=
    isWeightedHomogeneous_51 p a b δ E T ν l m Φ ha hb hΦ.isRelPrimeBind hdvd integerInProof_21 hΦ.iso mvPowerSeriesConstantCoeff_4 hrel hdir hcountImpl
  have hIsoIdentity := isWeightedHomogeneous_47 p a b δ Φ l m hΦ.iso hrel hdir
  have hIsWeightedHomogeneous_2 := isWeightedHomogeneous_53 p a b x ha hb hΦ.isRelPrimeBind hMulEqLtOfLeOfLt hMulNeZeroIffIdentity
  have hHgoodIdentity_2 := isWeightedHomogeneous_54 p a b δ Φ x hΦ hgood integerInProof_21 hx
  obtain ⟨i, lamBound_5, hHomogeneousIdentity, hLamBound_15⟩ : ∃ i, i ≤ p - 1 ∧
      IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (primeCondition_30 p a b _ _ Q₁ hIsWeightedHomogeneous_2),
      fun k hk hknImpl => Nat.findGreatest_is_greatest (P := P) hk hknImpl⟩
  have hTleImpl : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.factorialBound; omega)
    omega
  have hPowEqPolynomial : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hDy := isWeightedHomogeneous_49 p a b E Q₁.natDegree 2 ![castRingHomInProof p Φ, castRingHomInProof p (mvPolynomialInProof_15 a b x)]
    ![polynomialAlgebraMap p a b l m Φ, polynomialPderiv p b (mvPolynomialInProof_15 a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb hbpImpl hQ₁ rfl hPowEqPolynomial hCells_13
    (Fin.forall_fin_two.mpr ⟨⟨isWeightedHomogeneousArithmetic_3 hΦ.iso, hIsoIdentity, hPullEqIndep⟩,
      ⟨isWeightedHomogeneousArithmetic_3 (isWeightedHomogeneousArithmetic a b x), hIsWeightedHomogeneous_2, hHomogeneousIdentity⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact hHgoodIdentity_2.symm
      · exact hHgoodIdentity_2
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hDy
  obtain ⟨hi1, hEb⟩ := hHcell_2 Q₁.natDegree i hNatDegreeIdentity_5 hDy
  have hnot : ¬ IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) (i + 1) Q₁ :=
    hLamBound_15 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := isWeightedHomogeneous_52 p a b E i x Q₁ ha hb hΦ.isRelPrimeBind hMulEqLtOfLeOfLt hMulNeZeroIffIdentity hCells_13 hi1 hHomogeneousIdentity hnot
  have hzeroImpl : ∀ f : submoduleBinaryPolynomial p, f = 0 → evalIdentity_38 p a b x f = 0 := by
    intro f hf
    have := isWeightedHomogeneous_42 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have hMulEqBy_141 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have hmodImpl : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (sumPolynomialInProof p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact valueEqZero_1353 ha (succIterateSuccApply_3 isWeightedHomogeneous_35 hCells_13 (E / a)) hmodImpl
    have hSumPolynomialIdentity : sumPolynomialInProof p b 0 = 0 := by
      have h := (isWeightedHomogeneous_35 p a b 0 0 0).2.2.2
      simpa using h
    have : (sumPolynomialInProof p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed hSumPolynomialIdentity _
    exact hz (hzeroImpl _ this)
  refine ⟨Polynomial.C (castRingHomInProof p Φ ^ i) * (sumPolynomialInProof p b)^[i] Q₁, E - i * a + i * δ, T, ?_, hPowEqFieldSimp_2, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (natDegreeBound_30 isWeightedHomogeneous_35 b Q₁ i) hNatDegreeIdentity_5)
  · have hw := (isWeightedHomogeneousArithmetic_3 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact polynomialInProof_91 hw (succIterateSuccApply_3 isWeightedHomogeneous_35 hCells_13 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.factorialBound; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact hEb
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := succIterateSuccApply_6 primeCondition_29 hIsoIdentity hPullEqIndep i
    have h2 := isWeightedHomogeneous_48 p a b (p * ν - i) i (castRingHomInProof p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : evalIdentity_38 p a b x (Polynomial.C (castRingHomInProof p Φ ^ i)) ≠ 0 := by
      rw [isWeightedHomogeneous_42, map_pow, evalIdentity_483]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : evalIdentity_38 p a b x (Polynomial.C (castRingHomInProof p Φ ^ i) * (sumPolynomialInProof p b)^[i] Q₁) =
        evalIdentity_38 p a b x (Polynomial.C (castRingHomInProof p Φ ^ i)) * evalIdentity_38 p a b x ((sumPolynomialInProof p b)^[i] Q₁) := by
      simp only [evalIdentity_38, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end Arithmetic.Roth.WittDerivationOperator
