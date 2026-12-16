module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
public import P.EffectiveFunctionFields.DivisorialForms.MatrixAeval
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.PolynomialMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V.EffectiveForm AbcStatement UniqueFactorizationMonoid
open Corollaries.Curves.RadicalDivRadicalTheory

section Discriminant

private lemma discrEqNatDegree {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma discrNeZero_3 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : IsModel P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have isMaximalInProof_12 : (P.map φ).Monic := hm.map φ
  have hNatDegreeLeN_2 : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have oneLeExpExp : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, isMaximalInProof_12, oneLeExpExp⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have hdegImpl : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have hQeq : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) isMaximalInProof_12
      (minpoly.dvd L y oneLeExpExp) (by rw [hNatDegreeLeN_2, hdegImpl])
  have hsep : (P.map φ).Separable :=
    hQeq ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have hResultantIdentity : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, hNatDegreeLeN_2, derivative_map, resultant_map_map, hResultantIdentity, map_zero]

private lemma detLeCard_4 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma discrLePow_6 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (hdegImpl : DegreeLe P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have hNatDegreeLeN : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact hdegImpl.2 _
  have hPolynomialIdentity_33 : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact hNatDegreeLeN _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact hdegImpl.2 _
                 · simp
  rw [discrEqNatDegree hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (detLeCard_4 _ hPolynomialIdentity_33).trans ?_
  rw [Fintype.card_fin]
  have hn := hdegImpl.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section FilterCondition

private def mvPolynomialInProof_999 (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def mvPolynomialInProof_669 (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (mvPolynomialInProof_999 n g i) * X ^ i

private lemma mvPolynomialIdentity_656 (n g i : ℕ) : (mvPolynomialInProof_669 n g).coeff i = mvPolynomialInProof_999 n g i := by
  simp only [mvPolynomialInProof_669, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold mvPolynomialInProof_999
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def mvPolynomialGen_2 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma mvPolynomialIdentity_372 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : mvPolynomialGen_2 n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [mvPolynomialGen_2, MvPolynomial.optionEquivLeft_X_some]

private lemma mvPolynomialEqX_2 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    mvPolynomialGen_2 n g z (MvPolynomial.X none) = X := by
  simp [mvPolynomialGen_2, MvPolynomial.optionEquivLeft_X_none]

private lemma mvPolynomialEqP_19 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (mvPolynomialInProof_669 P.natDegree g).map (mvPolynomialGen_2 P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, mvPolynomialIdentity_656]
  unfold mvPolynomialInProof_999
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, mvPolynomialIdentity_372, mvPolynomialEqX_2]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end FilterCondition

section sylvesterInProof_6
variable {σ : Type}

private lemma boundedDegreeSylvester {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, Bounded b (f.coeff i)) (hh : ∀ i, Bounded b (h.coeff i)) :
    ∀ i j, Bounded b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, boundedDegreeMvPolynomial_3 _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, boundedDegreeMvPolynomial_3 _]

end sylvesterInProof_6

section sylvesterInProof_5

private lemma boundedDegreeMvPolynomial_82 (n g i : ℕ) : Bounded (2 * g + 2) (mvPolynomialInProof_999 n g i) := by
  unfold mvPolynomialInProof_999
  split_ifs with h1 h2
  · have := boundedDegreeMembership_2 Finset.univ _ fun (j : Fin (g + 1)) _ =>
      boundedDegree (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (boundedDegree_3 (boundedDegreeMvPolynomial (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (boundedDegree_4 (boundedDegreeMvPolynomial none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact boundedDegree (by omega) this
  · have := boundedDegreeMvPolynomial_4 (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact boundedDegree (by omega) this
  · exact boundedDegreeMvPolynomial_3 _

private lemma boundedDegreeDerivative (n g i : ℕ) (hn : n ≤ g) :
    Bounded (3 * g + 2) ((derivative (mvPolynomialInProof_669 n g)).coeff i) := by
  rw [coeff_derivative, mvPolynomialIdentity_656]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeMvPolynomial_82 n g (i + 1)) (boundedDegreeMvPolynomial_4 _ habs))
  · have : mvPolynomialInProof_999 n g (i + 1) = 0 := by
      unfold mvPolynomialInProof_999
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact boundedDegreeMvPolynomial_3 _

variable {F : Type} [Field F] [NumberField F]

private lemma heightNonneg (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _

private lemma heightNonneg_3 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height P := by
  unfold height
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => valueNonneg_2 _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _) hi
    · rw [notMem_support_iff.mp hj, valueEqZero_19]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  · rw [notMem_support_iff.mp hi, coeff_zero, valueEqZero_19]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _

private lemma discrLeFactorial {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (mvPolynomialInProof_669 n g).map (mvPolynomialGen_2 n g z) = P := mvPolynomialEqP_19 hm hdegImpl.2
  set Dg := resultant (mvPolynomialInProof_669 n g) (derivative (mvPolynomialInProof_669 n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = mvPolynomialGen_2 n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have hbdImpl : Bounded (2 * g * (5 * g + 2)) Dg := by
    have := boundedDegreeCard _ (boundedDegreeSylvester (b := 3 * g + 2) (mvPolynomialInProof_669 n g)
      (derivative (mvPolynomialInProof_669 n g)) n (n - 1)
      (fun i => boundedDegree (g := 2 * g + 2) (by omega)
        (by rw [mvPolynomialIdentity_656]; exact boundedDegreeMvPolynomial_82 n g i))
      (fun i => boundedDegreeDerivative n g i hdegImpl.1))
    rw [Fintype.card_fin] at this
    refine boundedDegree ?_ this
    have := hdegImpl.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (mvPolynomialGen_2 n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [mvPolynomialGen_2]
  have hH0 : 0 ≤ H := (heightNonneg P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (heightNonneg_3 P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast hdegImpl.1
  have hLtInProof_10 : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, unfoldLogHeightEq_2]
  rw [discrEqNatDegree hm hpos, hres, hLtInProof_10, hcoeff]
  refine (mvPolynomialLeSum (boundedDegreeMvPolynomial_47 Dg hbdImpl j) z).trans ?_
  gcongr

end sylvesterInProof_5

section Constants

private lemma factorialBound_31 {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    ContinuousOnIccCondition.factorialInProof_92 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have expIdentity : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have factorialBound : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ expIdentity
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans factorialBound
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.bLePow i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      ContinuousOnIccCondition.factorialInProof_92 n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold ContinuousOnIccCondition.factorialInProof_92
    exact hG.mulLeMax (hG.factorialLeExp h1) (hG.powLeExp h2)
  have hc1 : ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.mulLeMax hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.mulLeMax hN1 hN1)
  have submoduleMatrix_8 : ContinuousOnIccCondition.factorialInProof_92 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.mulLeMax (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have h6Impl := hG.add_memInProof h5 (one 5)
  have h7 := hG.mulLeMax (lv submoduleMatrix_8 (by norm_num)) h6Impl
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem liftCondition_85 : LiftCondition_194 := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm hdegImpl hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le hdegImpl.1
  have hH0 : 0 ≤ H := (heightNonneg P).trans hH
  have hΔ := discrNeZero_3 hP hm
  have hD := discrLePow_6 hm hpos hdegImpl
  obtain ⟨hK1, hK2⟩ := factorialBound_31 hL hg
  have hc0 : (0 : ℝ) ≤ ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (discrLeFactorial hm hpos hdegImpl hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 hH0, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, aDvdRadical _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (radicalLeFactorial P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((ContinuousOnIccCondition.factorialInProof_92 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (ContinuousOnIccCondition.factorialInProof_92 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have submoduleMatrix_8 : (0 : ℝ) ≤ ContinuousOnIccCondition.factorialInProof_92 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg submoduleMatrix_8 hH0]

end Corollaries.Curves
