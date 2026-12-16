import P.NumberFieldHouses.PlaneModels.LeftMulMatrixAdjoinRoot
import P.NumberFieldHouses.PlaneModels.SupportHouse

noncomputable section
namespace Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem houseEqOne_3 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem supportHouseEqZero_2 : supportHouse (0 : (𝓞 K)[X][X]) = 0 := by
  simp [supportHouse]

private theorem supportHouseIdentity (P : (𝓞 K)[X][X]) : supportHouse (-P) = supportHouse P := by
  simp [supportHouse, house]

private theorem supportHouseLeOne : supportHouse (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using supportHouseLeMax (1 : (𝓞 K)[X][X]) 0

private theorem supportHouseLeOne_8 (k : ℕ) : supportHouse ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : supportHouse (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [supportHouse, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [houseEqOne_3]
  refine (supportHouseLeMax X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem supportHouseBound_13 (P : (𝓞 K)[X][X]) (i : ℕ) : supportHouse (C (P.coeff i)) ≤ supportHouse P := by
  rw [supportHouseEqSupport]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using supportHouseNonneg P

private theorem supportHouseBound_15 (P Q : (𝓞 K)[X][X]) : supportHouse (P - Q) ≤ supportHouse P + supportHouse Q := by
  rw [sub_eq_add_neg, ← supportHouseIdentity Q]
  exact supportHouseBound_2 P (-Q)

private theorem supportHouseBound_19 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    supportHouse (∏ i ∈ s, F i) ≤ ∏ i ∈ s, supportHouse (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportHouseLeOne
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound _ _).trans (mul_le_mul_of_nonneg_left ih (supportHouseNonneg _))

private theorem supportHouseBound_28 {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    supportHouse (P %ₘ g) ≤ supportHouse P * (1 + supportHouse g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + supportHouse g := le_add_of_nonneg_right (supportHouseNonneg g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (supportHouseNonneg P) (one_le_pow₀ h1)
    have hgPImpl : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have hmodImpl : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have hLogLePow_16 : supportHouse Q ≤ supportHouse P * (1 + supportHouse g) := by
      have hTleImpl : supportHouse T ≤ supportHouse P * supportHouse g := by
        refine (supportHouseBound _ _).trans (mul_le_mul_of_nonneg_right ?_ (supportHouseNonneg g))
        refine (supportHouseBound _ _).trans ?_
        calc supportHouse (C P.leadingCoeff) * supportHouse (X ^ (P.natDegree - g.natDegree))
            ≤ supportHouse P * 1 := mul_le_mul (supportHouseBound_13 P _) (supportHouseLeOne_8 _)
              (supportHouseNonneg _) (supportHouseNonneg _)
          _ = supportHouse P := mul_one _
      calc supportHouse Q ≤ supportHouse P + supportHouse T := supportHouseBound_15 P T
        _ ≤ supportHouse P + supportHouse P * supportHouse g := by linarith
        _ = supportHouse P * (1 + supportHouse g) := by ring
    by_cases hAevalGtElim : Q = 0
    · rw [hmodImpl, hAevalGtElim, zero_modByMonic, supportHouseEqZero_2]
      exact mul_nonneg (supportHouseNonneg P) (pow_nonneg (zero_le_one.trans h1) _)
    have hLeadingCoeffNeLeadingCoeffNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hT0Impl : T ≠ 0 := mul_ne_zero (by simpa using hLeadingCoeffNeLeadingCoeffNeZero) hg.ne_zero
    have hNatDegreeIdentity_2 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using hLeadingCoeffNeLeadingCoeffNeZero) hg.ne_zero, natDegree_C_mul_X_pow _ _ hLeadingCoeffNeLeadingCoeffNeZero]
      omega
    have hLeadingCoeffIdentity_4 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have hMaxIdentity_9 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree hAevalGtElim (degree_sub_lt_left ?_ hP0 hLeadingCoeffIdentity_4.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hT0Impl, hNatDegreeIdentity_2]
    rw [hmodImpl]
    calc supportHouse (Q %ₘ g) ≤ supportHouse Q * (1 + supportHouse g) ^ Q.natDegree := ih _ hMaxIdentity_9 Q rfl
      _ ≤ supportHouse P * (1 + supportHouse g) * (1 + supportHouse g) ^ (n - 1) :=
        mul_le_mul hLogLePow_16 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (supportHouseNonneg P) (zero_le_one.trans h1))
      _ = supportHouse P * (1 + supportHouse g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem leftMulMatrixEqCoeff_3 {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem addLeExp_3 {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem logBound_6 {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem logLePow_27 {δ m : ℕ} {Λ L : ℝ} (M : ModelInProof K δ Λ) (A : (𝓞 K)[X][X])
    (hA : SizedImpl A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((leftMulMatrixAdjoinRoot M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := supportHouse M.g with hPInProof_3
  set E := supportHouse A * (1 + H) ^ (m + N) with hE
  have hH0 : 0 ≤ H := supportHouseNonneg M.g
  have hMemFilterIdentity : 1 ≤ 1 + H := le_add_of_nonneg_right hH0
  have hE0 : 0 ≤ E := mul_nonneg (supportHouseNonneg A) (pow_nonneg (zero_le_one.trans hMemFilterIdentity) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with hMatEqBy
  have hentry : ∀ i l, supportHouse (C (Mat i l)) ≤ E := by
    intro i l
    rw [hMatEqBy, leftMulMatrixEqCoeff_3]
    refine (supportHouseBound_13 _ _).trans ((supportHouseBound_28 M.monic _).trans ?_)
    have hdegImpl : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ hMemFilterIdentity hdegImpl) (pow_nonneg (zero_le_one.trans hMemFilterIdentity) _)
      (supportHouseNonneg A)
    calc supportHouse (A * X ^ (l : ℕ)) ≤ supportHouse A * 1 :=
          (supportHouseBound _ _).trans (mul_le_mul_of_nonneg_left (supportHouseLeOne_8 _) (supportHouseNonneg A))
      _ = supportHouse A := mul_one _
  have hchar : ∀ i l, supportHouse (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (supportHouseBound_15 _ _).trans (add_le_add ?_ (hentry i l))
    by_cases hilImpl : i = l
    · simpa [hilImpl] using supportHouseLeOne_8 (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ hilImpl, supportHouseEqZero_2]
  have hdetImpl : supportHouse (leftMulMatrixAdjoinRoot M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [leftMulMatrixAdjoinRoot, ← hMatEqBy, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive supportHouse supportHouseEqZero_2.le supportHouseBound_2 _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have hprodImpl : supportHouse (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (supportHouseBound_19 _ _).trans ?_
              calc ∏ i, supportHouse (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => supportHouseNonneg _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using hprodImpl
            · simpa [hs, Units.smul_def, supportHouseIdentity] using hprodImpl
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have hExpEqAddOneLeExp_5 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have realInProof_55 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := supportHouseLeExp M.sized.1
    push_cast at hs
    have toIntegerInProof : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hd1Impl : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (hExpEqAddOneLeExp_5 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 hd1Impl (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hAle : supportHouse A ≤ Real.exp (2 * m + L) := by
    calc supportHouse A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast supportHouseLeExp hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact hExpEqAddOneLeExp_5 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have hExpEqBy_55 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact addLeExp_3 (by positivity) realInProof_55
  have hExpEqBy_53 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine addLeExp_3 (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul hAle (pow_le_pow_left₀ (zero_le_one.trans hMemFilterIdentity) hExpEqBy_55 _)
            (pow_nonneg (zero_le_one.trans hMemFilterIdentity) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hfactImpl : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [hExpEqAddOneLeExp_5 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have hFactorialEqBy : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul hfactImpl (pow_le_pow_left₀ (by positivity) hExpEqBy_53 N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (logBound_6 (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((houseLeSupportHouse _ j k).trans (hdetImpl.trans hFactorialEqBy))

end Arithmetic.PlaneModel
