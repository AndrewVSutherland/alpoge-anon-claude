module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition12
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSupport

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def equivSumCongr_3 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) :
    ArithmeticAbelianHeightsCarrier_2 g M ≃ ArithmeticAbelianHeightsCarrier_2 g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma elimIdentity_88 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (x : ArithmeticAbelianHeightsCarrier_2 g M) :
    elimInProof_68 (equivSumCongr_3 σ x) = σ (elimInProof_68 x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma elimIdentity_80 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (x : ArithmeticAbelianHeightsCarrier_2 g M) : elimInProof_76 (equivSumCongr_3 σ x) = elimInProof_76 x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma elimIdentity_85 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (f : Fin g → ℚ)
    (x : ArithmeticAbelianHeightsCarrier_2 g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : CharZeroDerivationRankGermData g M × Fin g => f p.2)
        (equivSumCongr_3 σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : CharZeroDerivationRankGermData g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma elimIdentity_109 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (z : Fin g → ℂ)
    (x : ArithmeticAbelianHeightsCarrier_2 g M) :
    elimFderivSingle_2 M τ σ ε z x =
      ε (elimInProof_68 x) * elimFderivSingle M τ z (equivSumCongr_3 σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def elimInProof_124 (ε : CharZeroDerivationRankGermData g M → ℂ) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (elimInProof_68 x) ^ m x

private lemma elimIdentity_101 (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    elimInProof_124 ε m = ∏ s : ArithmeticAbelianHeightsCarrier_3 m, ε (elimInProof_68 s.1) := by
  rw [elimInProof_124, Fintype.prod_sigma]
  simp

private def mvPolynomialInProof_726 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (P : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) :
    MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) (P.coeff m * elimInProof_124 ε m)

private lemma evalIdentity_466 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) :
    eval (elimFderivSingle M τ z) (mvPolynomialInProof_726 σ ε P) =
      eval (elimFderivSingle_2 M τ σ ε z) P := by
  rw [eval_eq' (elimFderivSingle_2 M τ σ ε z), mvPolynomialInProof_726, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [elimIdentity_109, mul_pow, Finset.prod_mul_distrib, elimInProof_124,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (equivSumCongr_3 σ).symm _ _ fun y => by simp

private lemma supportCoeffEqCoeff_10 (P : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ)
    (S : Finset (ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    supportCoeff_10 P A v = ∑ m ∈ S, P.coeff m * matrixElim_6 m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma supportCoeffEqSupport (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (P : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    supportCoeff_10 (mvPolynomialInProof_726 σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * elimInProof_124 ε m *
        matrixElim_6 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (equivSumCongr_3 σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (equivSumCongr_3 σ x)
  have hcoeff : ∀ m ∈ P.support,
      (mvPolynomialInProof_726 σ ε P).coeff (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) =
        P.coeff m * elimInProof_124 ε m := by
    intro m hm
    rw [mvPolynomialInProof_726, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (mvPolynomialInProof_726 σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (equivSumCongr_3 σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [mvPolynomialInProof_726, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [supportCoeffEqCoeff_10 _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma matrixIdentity_1252 (hM : 0 < M) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ | matrixInProof_396 n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : elimInProof_85 n s j * elimInProof_85 n s j ≤ A j j := by
    rw [← hn, matrixInProof_396, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => elimInProof_85 n s j * elimInProof_85 n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : elimInProof_85 n s j =
      (n s j : ℚ) + (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have ha1Impl : (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((elimInProof_68 s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (elimInProof_85 n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (elimInProof_85 n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def finsuppEquivMapDomain_2 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) ≃ ArithmeticAbelianHeightsCarrier_3 m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (equivSumCongr_3 σ).symm

private lemma finsuppEqSum_24 {X : Type*} [AddCommMonoid X]
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ)
    (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) (f : ArithmeticAbelianHeightsCarrier_2 g M → (Fin g → ℤ) → X) :
    ∑ s : ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m), f s.1 (n (finsuppEquivMapDomain_2 σ m s)) =
      ∑ s : ArithmeticAbelianHeightsCarrier_3 m, f (equivSumCongr_3 σ s.1) (n s) :=
  Fintype.sum_equiv (finsuppEquivMapDomain_2 σ m) _ _ fun s => by
    show f s.1 _ = f (equivSumCongr_3 σ ((equivSumCongr_3 σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma applySymmApplyEq_2 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (s : ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m)) :
    s.1 = equivSumCongr_3 σ (finsuppEquivMapDomain_2 σ m s).1 :=
  ((equivSumCongr_3 σ).apply_symm_apply s.1).symm

private lemma elimIdentity_118 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ)
    (s : ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m)) :
    elimInProof_85 (fun s => n (finsuppEquivMapDomain_2 σ m s)) s = elimInProof_85 n (finsuppEquivMapDomain_2 σ m s) := by
  funext j
  simp only [elimInProof_85]
  rw [applySymmApplyEq_2 σ m s, elimIdentity_88, hσ1]

private lemma expIdentity_265 (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      expInProof_17 M k ^ x := by
  rw [expInProof_17, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma expIdentity_196 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have hM0Impl : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, expIdentity_265, map_zpow₀, hφ, ← expIdentity_265,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma elimEqExpElim (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (hσ : ∀ c, σ c = modLt hM k c)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) :
    elimInProof_124 (expInProof_14 M k) m * expElim_2 (fun s => n (finsuppEquivMapDomain_2 σ m s)) =
      φ (expElim_2 n) := by
  have permInProof_11 := finsuppEqSum_24 σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((elimInProof_68 x).1 j : ℕ) : ℚ) / M) *
      (((elimInProof_68 x).2 j : ℕ) : ℚ) / M
  simp only [expElim_2, elimInProof_85]
  rw [permInProof_11, elimIdentity_101]
  simp only [elimIdentity_88, hσ, modLt, expInProof_14, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact expIdentity_196 φ k hφ hM (n s j) _ _

private lemma elimEqMatrixElim (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (hσ : ∀ c, σ c = modLt hM k c)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    elimInProof_124 (expInProof_14 M k) m *
        matrixElim_6 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) A v =
      φ (matrixElim_6 m A v) := by
  have hσ1 : ∀ x : ArithmeticAbelianHeightsCarrier_2 g M,
      (elimInProof_68 (equivSumCongr_3 σ x)).1 = (elimInProof_68 x).1 := by
    intro x
    rw [elimIdentity_88, hσ]
    rfl
  have hEquivMapDomain : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have hUnfoldIdentity : ∀ n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ,
      matrixInProof_396 (fun s => n (finsuppEquivMapDomain_2 σ m s)) = matrixInProof_396 n := by
    intro n
    simp only [matrixInProof_396, elimIdentity_118 σ hEquivMapDomain m n]
    exact Equiv.sum_comp (finsuppEquivMapDomain_2 σ m)
      (fun s => Matrix.of fun j l => elimInProof_85 n s j * elimInProof_85 n s l)
  have hz : ∀ n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ,
      elimInProof_65 (fun s => n (finsuppEquivMapDomain_2 σ m s)) = elimInProof_65 n := by
    intro n
    have hFinsuppEquivMapDomain : ∀ s : ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m),
        elimInProof_76 s.1 = elimInProof_76 (finsuppEquivMapDomain_2 σ m s).1 := fun s => by
      rw [applySymmApplyEq_2 σ m s, elimIdentity_80]
    simp only [elimInProof_65, elimIdentity_118 σ hEquivMapDomain m n, hFinsuppEquivMapDomain]
    exact Equiv.sum_comp (finsuppEquivMapDomain_2 σ m)
      (fun s => if elimInProof_76 s.1 then elimInProof_85 n s else 0)
  have hw : ∀ n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ,
      elimInProof_92 (fun s => n (finsuppEquivMapDomain_2 σ m s)) = elimInProof_92 n := by
    intro n
    unfold elimInProof_92
    refine Fintype.prod_equiv (finsuppEquivMapDomain_2 σ m) _ _ fun s => ?_
    rw [elimIdentity_118 σ hEquivMapDomain m n s]
    conv_lhs => rw [applySymmApplyEq_2 σ m s]
    exact elimIdentity_85 σ (elimInProof_85 n (finsuppEquivMapDomain_2 σ m s)) _
  let E : {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ // matrixInProof_396 n = A ∧ elimInProof_65 n = v} ≃
      {n : ArithmeticAbelianHeightsCarrier_3 (Finsupp.equivMapDomain (equivSumCongr_3 σ) m) → Fin g → ℤ //
        matrixInProof_396 n = A ∧ elimInProof_65 n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (finsuppEquivMapDomain_2 σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ matrixInProof_396 (fun s => n (finsuppEquivMapDomain_2 σ m s)) = A ∧
        elimInProof_65 (fun s => n (finsuppEquivMapDomain_2 σ m s)) = v
      rw [hUnfoldIdentity, hz]
  have : Finite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ //
      matrixInProof_396 n = A ∧ elimInProof_65 n = v} :=
    ((matrixIdentity_1252 hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ //
      matrixInProof_396 n = A ∧ elimInProof_65 n = v}
  unfold matrixElim_6
  rw [← Equiv.tsum_eq E (fun n => (elimInProof_92 n.1 : ℂ) * expElim_2 n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (finsuppEquivMapDomain_2 σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← elimEqExpElim hM φ k hφ σ hσ m n.1]
  ring

private theorem mvPolynomialExp_4 (hM : 0 < M)
    (h : MvPolynomialMatrixCondition_3 g M) : CoprimeExpCondition_3 g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (mvPolynomialInProof_726 σ (expInProof_14 M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [evalIdentity_466] at hs
  have hc : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      supportCoeff_10 (mvPolynomialInProof_726 σ (expInProof_14 M k) (Q.map (φ : ℂ →+* ℂ))) AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 =
        φ (supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) := by
    intro AlgebraicNumbersAddMonoidEndData
    rw [supportCoeffEqSupport,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, supportCoeff_10, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, elimEqMatrixElim hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem matrixSupport_2 (g M : ℕ) (hM : 0 < M) :
    CoprimeExpCondition_3 g M hM :=
  mvPolynomialExp_4 hM matrixSupport

end Arithmetic.AbelianHeights
