module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace MvPolynomialMatrixCarrier
open BinaryForms MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem pEqRange (m : ProjectiveVarietiesCondition n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : ProjectiveVarietiesCondition n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def eeInProof (m : ProjectiveVarietiesCondition n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem arithmeticEq_2 (m : ProjectiveVarietiesCondition n) (i : Fin 3) : eeInProof m i = m.1 i := rfl

theorem injectiveInProof_21 : Function.Injective (eeInProof : ProjectiveVarietiesCondition n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem degreeEqN_4 (m : ProjectiveVarietiesCondition n) : (eeInProof m).degree = n := by
  simp [Finsupp.degree_eq_sum, pEqRange]

theorem addEqN (σ : Equiv.Perm (Fin 3)) (m : ProjectiveVarietiesCondition n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (pEqRange m)

theorem fEqCoeff_2 {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : ProjectiveVarietiesCondition n, monomial (eeInProof m) (f.coeff (eeInProof m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : eeInProof (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [injectiveInProof_21.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ degreeEqN_4 m) hd).symm

def natDegreeNeEval (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def scalarColumnImage (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, natDegreeNeEval g r ^ a r

theorem scalarColumnImageIdentity_8 (g : Matrix (Fin 3) (Fin 3) K) (m m' : ProjectiveVarietiesCondition n) :
    matrixInProof_210 g n m m' = (scalarColumnImage g m'.1).coeff (eeInProof m) := rfl

theorem isHomogeneousInProof_6 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (natDegreeNeEval g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem scalarColumnImageIsHomogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : ProjectiveVarietiesCondition n) :
    (scalarColumnImage g m.1).IsHomogeneous n := by
  simpa [pEqRange, scalarColumnImage] using IsHomogeneous.prod Finset.univ (fun r => natDegreeNeEval g r ^ m.1 r) _
    fun r _ => (isHomogeneousInProof_6 g r).pow (m.1 r)

theorem sumEqSingleEq_2 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    natDegreeNeEval g r = X i := by
  simp [natDegreeNeEval, h, Pi.single_apply]

theorem mvPolynomialEqMonomial_3 (m : ProjectiveVarietiesCondition n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (eeInProof m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem monomialEqMvPolynomial (k : ProjectiveVarietiesCondition n) (c : K) :
    monomial (eeInProof k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [mvPolynomialEqMonomial_3, C_mul_monomial, mul_one]

theorem matrixEqOne_22 : matrixInProof_210 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [scalarColumnImageIdentity_8, scalarColumnImage, natDegreeNeEval, Matrix.one_apply, mvPolynomialEqMonomial_3, coeff_monomial,
    injectiveInProof_21.eq_iff, eq_comm]

theorem aevalIdentity_103 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (natDegreeNeEval γ) (natDegreeNeEval g r) = natDegreeNeEval (g * γ) r := by
  simp only [natDegreeNeEval, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem mulIdentity_107 (g γ : Matrix (Fin 3) (Fin 3) K) :
    matrixInProof_210 (g * γ) n = matrixInProof_210 γ n * matrixInProof_210 g n := by
  ext m m'
  have hc : scalarColumnImage (g * γ) m'.1 = ∑ k : ProjectiveVarietiesCondition n, C ((scalarColumnImage g m'.1).coeff (eeInProof k)) * scalarColumnImage γ k.1 := by
    simpa only [map_sum, monomialEqMvPolynomial, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aevalIdentity_103, scalarColumnImage] using congrArg (aeval (natDegreeNeEval γ)) (fEqCoeff_2 (scalarColumnImageIsHomogeneous g m'))
  simp only [scalarColumnImageIdentity_8, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : ProjectiveVarietiesCondition n) : ProjectiveVarietiesCondition (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, pEqRange])

theorem algebraMapIdentity_54 (i : Fin 3) (m : ProjectiveVarietiesCondition n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem injectiveInProof_8 (i : Fin 3) : Function.Injective (up i : ProjectiveVarietiesCondition n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [algebraMapIdentity_54] using congrFun (congrArg Subtype.val h) k

theorem neZeroLeLog {i : Fin 3} {m : ProjectiveVarietiesCondition (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, pEqRange]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem addIdentity_621 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : ProjectiveVarietiesCondition n) : matrixInProof_210 g (n + 1) (up i m) (up r m') = matrixInProof_210 g n m m' := by
  have hcol : scalarColumnImage g (up r m').1 = scalarColumnImage g m'.1 * X i := by
    simp only [scalarColumnImage, algebraMapIdentity_54, pow_add, Finset.prod_mul_distrib]
    simp [← sumEqSingleEq_2 h, pow_ite]
  have he : eeInProof (up i m) = eeInProof m + Finsupp.single i 1 := by
    ext k
    simp [algebraMapIdentity_54, Finsupp.single_apply, eq_comm]
  rw [scalarColumnImageIdentity_8, scalarColumnImageIdentity_8, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem arithmeticActionIdentity_64 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : ProjectiveVarietiesCondition (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    arithmeticAction W (matrixInProof_210 g (n + 1)) y ∘ up i = arithmeticAction W (matrixInProof_210 g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, arithmeticActionEqSum]
  refine (Fintype.sum_of_injective (up r) (injectiveInProof_8 r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (neZeroLeLog h0)), smul_zero]
  · rw [addIdentity_621 h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : ProjectiveVarietiesCondition n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem sliceEqR : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem sliceEqSub_2 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem sliceEqSub : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem mIdentity_21 (σ : Equiv.Perm (Fin 3)) {m m' : ProjectiveVarietiesCondition n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := addEqN σ m
    have := addEqN σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem injectiveSlice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← sliceEqR σ hd r, ← sliceEqR σ hd r', h])

theorem isFiniteMeasureEqStep (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : ProjectiveVarietiesCondition n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := addEqN σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, mIdentity_21 σ ?_ ?_⟩
  · rw [sliceEqR]
  · rw [sliceEqSub, h]

open Polynomial in
def aevalNeZero (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem monomialEqPolynomial_5 (τ : Equiv.Perm (Fin 3)) (k : ProjectiveVarietiesCondition n) (c : K) :
    aevalNeZero K τ (monomial (eeInProof k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [monomialEqMvPolynomial, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [aevalNeZero, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem coeffIdentity_33 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : ProjectiveVarietiesCondition n) : ((aevalNeZero K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (eeInProof m) := by
  conv_lhs => rw [fEqCoeff_2 hf]
  simp only [map_sum, monomialEqPolynomial_5, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (mIdentity_21 τ h0 h2) hk

def SubmatrixCondition (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem SubmatrixCondition.scalarColumnImageEqPolynomial (hg : SubmatrixCondition g σ τ h) (a : Fin 3 → ℕ) : aevalNeZero K τ (scalarColumnImage g a) =
    Polynomial.monomial (a (σ 2)) (rowPolynomial h 0 ^ a (σ 0) * rowPolynomial h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, aevalNeZero K τ (natDegreeNeEval g (σ j)) =
      ![Polynomial.C (rowPolynomial h 0), Polynomial.C (rowPolynomial h 1), Polynomial.X] j := by
    intro j
    rw [natDegreeNeEval, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, aevalNeZero, rowPolynomial, Polynomial.algebraMap_apply]
  rw [scalarColumnImage, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem SubmatrixCondition.arithmeticActionIdentity_45 (hg : SubmatrixCondition g σ τ h) {d : ℕ} (hd : d ≤ n) (y : ProjectiveVarietiesCondition n → W) :
    arithmeticAction W (matrixInProof_210 g n) y ∘ slice τ hd = arithmeticAction W (symPowMatrix h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : ProjectiveVarietiesCondition n), matrixInProof_210 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (rowPolynomial h 0 ^ m'.1 (σ 0) * rowPolynomial h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [scalarColumnImageIdentity_8, ← coeffIdentity_33 τ (scalarColumnImageIsHomogeneous g m') (slice τ hd r), hg.scalarColumnImageEqPolynomial,
      sliceEqSub, sliceEqR, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, arithmeticActionEqSum, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (injectiveSlice σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (isFiniteMeasureEqStep σ hd h2) hx) fun x => ?_).symm
  simp [sliceEqR, sliceEqSub_2, sliceEqSub, symPowMatrix]

end MvPolynomialMatrixCarrier
end ArithmeticProofFramework.ResidueGeometry
