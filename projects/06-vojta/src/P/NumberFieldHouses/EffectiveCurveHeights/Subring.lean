import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity
import P.NumberFieldHouses.HomogeneousProjections.MvPolynomialIsHomogeneous
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot

noncomputable section
namespace Arithmetic.D.PhaseSurjectiveSurjectivePhaseData
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def subringInProof_72 (m j : K) : subringInProof_4 K →ₐ[K] subringInProof_4 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem subringEqMvPolynomial_4 (m j : K) :
    subringInProof_72 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [subringInProof_72]

@[simp] theorem subringEqMvPolynomial_2 (m j : K) :
    subringInProof_72 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [subringInProof_72]

@[simp] theorem subringEqMvPolynomial_3 (m j c : K) : subringInProof_72 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [subringInProof_72]

def subringInProof_265 (m j : K) : subringInProof_4 K →ₐ[K] subringInProof_4 K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def subringInProof_305 {m : K} (hm : m ≠ 0) (j : K) : subringInProof_4 K ≃ₐ[K] subringInProof_4 K :=
  AlgEquiv.ofAlgHom (subringInProof_72 m j) (subringInProof_265 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : subringInProof_4 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [subringInProof_265, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, subringEqMvPolynomial_3, subringEqMvPolynomial_4,
          subringEqMvPolynomial_2]
        linear_combination (MvPolynomial.X 0 : subringInProof_4 K) * h
      · simp only [subringInProof_265, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, subringEqMvPolynomial_3,
          subringEqMvPolynomial_2]
        linear_combination (MvPolynomial.X 1 : subringInProof_4 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : subringInProof_4 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, subringEqMvPolynomial_4, AlgHom.coe_id, id_eq]
        simp only [subringInProof_265, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : subringInProof_4 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, subringEqMvPolynomial_2, AlgHom.coe_id, id_eq]
        simp only [subringInProof_265, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : subringInProof_4 K) * h)

theorem subringIdentity_29 {m : K} (hm : m ≠ 0) (j : K) (p : subringInProof_4 K) :
    subringInProof_305 hm j p = subringInProof_72 m j p := rfl

theorem subringIsHomogeneous_3 (m j : K) {p : subringInProof_4 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (subringInProof_72 m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → subringInProof_4 K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (isHomogeneousInProof_30 (MvPolynomial.isHomogeneous_X K 0) m).add
          (isHomogeneousInProof_30 (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact isHomogeneousInProof_30 (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem mvPolynomialIdentity_58 (m j : K) (x z : K) (p : subringInProof_4 K) :
    MvPolynomial.eval ![x, z] (subringInProof_72 m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem mvPolynomialIdentity_283 (m j : K) (p : subringInProof_4 K) :
    MvPolynomial.pderiv 0 (subringInProof_72 m j p) = MvPolynomial.C m * subringInProof_72 m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (subringInProof_72 m j p) = MvPolynomial.C m * subringInProof_72 m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * subringInProof_72 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨hCoeId, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hCoeId, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, subringEqMvPolynomial_4, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, subringEqMvPolynomial_3]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, subringEqMvPolynomial_2, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, subringEqMvPolynomial_3]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem mvPolynomialIdentity_21 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [finsuppEqAdd_2] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem evalIdentity_107 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mvPolynomialIdentity_21 (hG.hom i hiN), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel hiN]
  rw [e, pow_add]
  ring

theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) :
    (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [natDegreeBound, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem subringEqMvPolynomial_7 (G : (subringInProof_4 K)[X]) (α β m j : K) (lam : subringInProof_4 K) :
    mvPolynomialLam (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * subringInProof_72 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (mvPolynomialLam G α β lam).map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) := by
  ext1 n
  simp only [mvPolynomialLam, coeff_add, coeff_C_mul, coeffEqMvPolynomial_2, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(mvPolynomialIdentity_283 m j (G.coeff n)).1, (mvPolynomialIdentity_283 m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, subringEqMvPolynomial_3, map_natCast, map_one]
  ring

omit [Field K] in
theorem normIff_13 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem subringMvPolynomial_7 (m j : K) (i : Fin 2) :
    (subringInProof_72 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := subringIsHomogeneous_3 m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem subringLeTotalDegree (m j : K) (p : subringInProof_4 K) :
    (subringInProof_72 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (subringInProof_72 m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (subringMvPolynomial_7 m j i).totalDegree_le
  have hmono : subringInProof_72 m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (subringInProof_72 m j (MvPolynomial.X 0) ^ e 0 *
        subringInProof_72 m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, subringEqMvPolynomial_3, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (subringInProof_72 m j (MvPolynomial.X 0)).totalDegree + e 1 * (subringInProof_72 m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem mvPolynomialEqSubring {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) =
      (subringInProof_72 (φ m) (φ j) : subringInProof_4 L →+* subringInProof_4 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem finrankBoundEqSubring {G : (subringInProof_4 K)[X]} (hG : G.Monic) (m j : K) :
    finrankBound (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)) (derivative (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K))) =
      subringInProof_72 m j (finrankBound G (derivative G)) := by
  rw [derivative_map, finrankBound, finrankBound]
  exact (normIdentity_4 (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) hG (derivative G)).symm

theorem dataSubring {a N : ℕ} {G : (subringInProof_4 K)[X]} {α β : K} {lam : subringInProof_4 K} (hD : DataImpl a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    DataImpl a N (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * subringInProof_72 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact subringIsHomogeneous_3 m j (hD.form.hom i hi)⟩
  hlam := isHomogeneousInProof_30 (subringIsHomogeneous_3 m j hD.hlam) _
  vanishingIdealEqIdeal := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, mvPolynomialEqSubring, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (subringInProof_305 hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.vanishingIdealEqIdeal
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : subringInProof_4 K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [finrankBoundEqSubring hD.form.monic] at h1
    rw [subringEqMvPolynomial_7, finrankBound, normIff_13 hu,
      ← normIdentity_4 (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) hD.form.monic] at h2
    have k1Impl : (subringInProof_305 hm j).symm h ∣ finrankBound G (derivative G) := by
      have := map_dvd (subringInProof_305 hm j).symm h1
      rwa [← subringIdentity_29 hm j, AlgEquiv.symm_apply_apply] at this
    have k2Impl : (subringInProof_305 hm j).symm h ∣ finrankBound G (mvPolynomialLam G α β lam) := by
      have := map_dvd (subringInProof_305 hm j).symm h2
      rwa [RingHom.coe_coe, ← subringIdentity_29 hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ k1Impl k2Impl
    have hdegImpl : h.totalDegree ≤ ((subringInProof_305 hm j).symm h).totalDegree := by
      have := subringLeTotalDegree m j ((subringInProof_305 hm j).symm h)
      rwa [← subringIdentity_29 hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem subringEqEval {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (m j s t : K) (hjtImpl : 1 + j * t ≠ 0) :
    (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hvImpl : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvPolynomialIdentity_58, hvImpl]
  rw [eval₂_map, hf, evalIdentity_107 hG]

end Model

section SubgroupCoreConditionCondition
variable {R : Type} [CommRing R]

theorem coeffEqSupport_11 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem coeffEqSupport_8 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem eIdentity_14 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (heImpl : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 heImpl)
  rw [finsuppEqAdd_2] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem supportEqCoeff_4 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (eIdentity_14 hp hb.1 he i hb.2) hbe

theorem coeffIdentity_62 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [coeffEqSupport_11]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact supportEqCoeff_4 hp he.1 1

theorem coeffIdentity_108 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [coeffEqSupport_11, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb hbnImpl
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [finsuppEqAdd_2] at hw
    exact absurd (dEqFinsupp_2 (by omega) hw) hbnImpl
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem valueNeZero_80 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [coeffEqSupport_8, supportEqCoeff_4 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem natDegreeLeN_3 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeffEqSupport_8]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [finsuppEqAdd_2] at hw
  omega

end SubgroupCoreConditionCondition

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem mvPolynomialPderiv {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [finsuppEqAdd_2] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem derivativeEqMvPolynomial {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem derivativeCoeff {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivativeEqMvPolynomial]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

omit [Field K] in
theorem laurentSeriesEqZero {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [derivativeEqMvPolynomial, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem SubfieldWittVectorCondition.monicDeg_2 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : MvPolynomialMonicMonicWittVectorData a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem lamEqMvPolynomial (G : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K) (i : ℕ) :
    (mvPolynomialLam G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [mvPolynomialLam, coeff_add, coeff_C_mul, coeffEqMvPolynomial_2]

theorem lamEqZero_5 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (α β : K) (lam : subringInProof_4 K) (i : ℕ)
    (hi : N ≤ i) : (mvPolynomialLam G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [lamEqMvPolynomial, hc, laurentSeriesEqZero (SubfieldWittVectorCondition.monicDeg_2 hG) i hi]
  simp

theorem lamCoeff_2 {a N : ℕ} {G : (subringInProof_4 K)[X]} {α β : K} {lam : subringInProof_4 K} (hD : DataImpl a N G α β lam)
    (i : ℕ) : ((mvPolynomialLam G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := mvPolynomialPderiv hc 0
    have h2 := mvPolynomialPderiv hc 1
    have hdegImpl : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [hdegImpl] at h1 h2
    have h4 := hD.hlam.mul (derivativeCoeff (SubfieldWittVectorCondition.monicDeg_2 hD.form) i)
    have coeffInProof_54 : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [coeffInProof_54] at h4
    rw [lamEqMvPolynomial]
    exact ((isHomogeneousInProof_30 h1 α).add (isHomogeneousInProof_30 h2 β)).add h4
  · rw [lamEqZero_5 hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem finrankBoundDerivative {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    (finrankBound G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  finrankBoundIsHomogeneous hG (derivativeCoeff (SubfieldWittVectorCondition.monicDeg_2 hG)) (fun i hi => laurentSeriesEqZero (SubfieldWittVectorCondition.monicDeg_2 hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem finrankBoundNeZero {a N : ℕ} {G : (subringInProof_4 K)[X]} {α β : K} {lam : subringInProof_4 K} (hD : DataImpl a N G α β lam) :
    finrankBound G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have e3Impl : N * (a * N) = a * N * N := mul_comm _ _
  have e4 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases mvPowerSeriesConstantCoeff_4 : finrankBound G (mvPolynomialLam G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [mvPowerSeriesConstantCoeff_4]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := finrankBoundIsHomogeneous hD.form (w := a * N - 1) (lamCoeff_2 hD)
      (fun i hi => lamEqZero_5 hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree mvPowerSeriesConstantCoeff_4] at h
    omega

end Discriminant

section Transfer

theorem isHomogeneousInProof_3 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem monicMvPolynomial {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : MvPolynomialMonicMonicWittVectorData a N (G.map (MvPolynomial.map f))) : MvPolynomialMonicMonicWittVectorData a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := isHomogeneousInProof_3 hf (by rw [← coeff_map]; exact h.hom i hi)

theorem evalEqMvPolynomial {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem mvPolynomialIdentity_96 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end Arithmetic.D.PhaseSurjectiveSurjectivePhaseData
