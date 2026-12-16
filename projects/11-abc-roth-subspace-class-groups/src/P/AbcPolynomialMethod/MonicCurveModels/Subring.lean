import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic
open Polynomial D

section SubfieldWittVectorCondition
variable {F : Type} [Field F]

def subringInProof_110 (f : F[X]) (n : ℕ) : subringInProof_4 F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def subringInProof_82 (f : F[X]) (n N : ℕ) : (subringInProof_4 F)[X] := X ^ N - C (subringInProof_110 f n)

theorem subringIsHomogeneous (f : F[X]) (n : ℕ) : (subringInProof_110 f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem mvPolynomialEqEval_17 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (subringInProof_110 f n) = f.eval t := by
  rw [subringInProof_110, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem subringNeZero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    subringInProof_110 f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [subringInProof_110] using h

theorem subringMonic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (subringInProof_82 f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem subringEqN (f : F[X]) (n N : ℕ) : (subringInProof_82 f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem subringInProof_144 (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : SubfieldWittVectorCondition a N (subringInProof_82 f (a * N) N) where
  monic := subringMonic f _ hN
  deg := subringEqN f _ N
  hom i hi := by
    rw [subringInProof_82, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hi0Impl
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (subringIsHomogeneous               f _).neg
    · by_cases hiN : i = N
      · subst hiN
        simp only [ite_true, hi0Impl.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [hiN, hi0Impl.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem subringEqEval_2 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (subringInProof_82 f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [subringInProof_82, eval₂_sub, mvPolynomialEqEval_17 hn]

end SubfieldWittVectorCondition

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private theorem abcStatementIdentity (x : F) : AbcStatement.ht (-x) = AbcStatement.ht x := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_neg]

private theorem valueNonneg_18 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem subringIdentity_30 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : hP (subringInProof_110 f n) = hU f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold hP hU subringInProof_110
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem supportCoeffBound_17 {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    supportCoeff_3 (subringInProof_82 f n N) ≤ hU f := by
  classical
  have hnn : ∀ P : subringInProof_4 F, 0 ≤ hP P := fun P => Finset.sum_nonneg fun _ _ => valueNonneg_18 _
  have hsub : (subringInProof_82 f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, subringInProof_82, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold supportCoeff_3
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have hLtOfLeOfLtIdentity_2 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair hLtOfLeOfLtIdentity_2]
  have hc0 : (subringInProof_82 f n N).coeff 0 = -subringInProof_110 f n := by
    simp [subringInProof_82, coeff_X_pow, hLtOfLeOfLtIdentity_2]
  have cardInProof_126 : (subringInProof_82 f n N).coeff N = 1 := by
    simp [subringInProof_82, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero hLtOfLeOfLtIdentity_2.symm).ne']
  have hneg : hP (-subringInProof_110 f n) = hP (subringInProof_110 f n) := by
    unfold hP
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, abcStatementIdentity]
  have honeImpl : hP (1 : subringInProof_4 F) = 0 := by
    unfold hP
    rw [MvPolynomial.support_one]
    simp [AbcStatement.ht, Height.logHeight₁_one]
  rw [hc0, cardInProof_126, hneg, honeImpl, subringIdentity_30 hn, add_zero]

end HyperbolicUniformPointsCondition

end ExplicitBounds.CurveHeights
