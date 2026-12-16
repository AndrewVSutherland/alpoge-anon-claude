module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.RationalValues

namespace ValuationFilterCondition

open Polynomial

theorem supportEqHeight (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem finrankPos {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← supportEqHeight]
  exact MvPolynomial.le_totalDegree hm

theorem mvPolynomialEqSupport_38 (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem mvPolynomialIdentity_247 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := mvPolynomialEqSupport_38 f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (finrankPos hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mvPolynomialEqSupport_38]

theorem injectiveGtMvPolynomial {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [mvPolynomialIdentity_247 hf b (-a), mvPolynomialIdentity_247 hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def aevalNeIdeal (c : ℚ) : BinaryPolynomialImpl := C X + C (C c) * X

theorem natDegreeLeOne_8 (c : ℚ) : (aevalNeIdeal c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem coeffIdentity_392 (c : ℚ) : (aevalNeIdeal c).coeff 1 = C c := by
  simp [aevalNeIdeal]

def binaryPolynomial_26 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : BinaryPolynomialImpl :=
  MvPolynomial.eval₂ (C.comp C) ![aevalNeIdeal c, X] f

theorem binaryPolynomialEqMvPolynomial (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (binaryPolynomial_26 f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, binaryPolynomial_26, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [aevalNeIdeal]

theorem binaryPolynomialEqSupport (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    binaryPolynomial_26 f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (aevalNeIdeal c ^ m 0 * X ^ m 1) := by
  simp [binaryPolynomial_26, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem binaryPolynomialLeAdd (c a : ℚ) (i j : ℕ) :
    (C (C a) * (aevalNeIdeal c ^ i * X ^ j) : BinaryPolynomialImpl).natDegree ≤ i + j := by
  calc (C (C a) * (aevalNeIdeal c ^ i * X ^ j) : BinaryPolynomialImpl).natDegree ≤ (aevalNeIdeal c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (aevalNeIdeal c ^ i).natDegree + (X ^ j : BinaryPolynomialImpl).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (natDegreeLeOne_8 c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem chartEqMvPolynomial (c a : ℚ) (i j : ℕ) :
    (C (C a) * (aevalNeIdeal c ^ i * X ^ j) : BinaryPolynomialImpl).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (natDegreeLeOne_8 c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, coeffIdentity_392, map_mul, map_pow]

def supportTotalDegree (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem binaryPolynomialLeTotalDegree (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (binaryPolynomial_26 f c).natDegree ≤ f.totalDegree := by
  rw [binaryPolynomialEqSupport]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (binaryPolynomialLeAdd c _ _ _).trans (finrankPos hm)

theorem binaryPolynomialEqEval (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (binaryPolynomial_26 f c).coeff f.totalDegree = C ((supportTotalDegree f).eval c) := by
  rw [binaryPolynomialEqSupport, finsetSum_coeff, supportTotalDegree, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, chartEqMvPolynomial]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((binaryPolynomialLeAdd c _ _ _).trans_lt
      (lt_of_le_of_ne (finrankPos hm) h))]
    simp

theorem valueNeZero_616 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : supportTotalDegree f ≠ 0 := by
  have hNeInProof : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hNeInProof fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← supportEqHeight, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [supportTotalDegree, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h0Impl
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem bijectiveGtAdd (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end ValuationFilterCondition

open Polynomial ValuationFilterCondition in
theorem mvPolynomialDvdAeval : ValuationFilterCondition := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact injectiveGtMvPolynomial (by omega) hf.1
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hd
  have hallImpl : ¬ ∀ r, (supportTotalDegree f).eval r = 0 := fun h =>
    valueNeZero_616 rEqZero (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 hallImpl
  set e := (supportTotalDegree f).eval c
  have hcoeff : (C (C e⁻¹) * binaryPolynomial_26 f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, binaryPolynomialEqEval, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hdegImpl : (C (C e⁻¹) * binaryPolynomial_26 f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (binaryPolynomialLeTotalDegree f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * binaryPolynomial_26 f c, ?_, hdegImpl ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, hdegImpl, hcoeff]
  · have h : ev (C (C e⁻¹) * binaryPolynomial_26 f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, binaryPolynomialEqMvPolynomial]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (bijectiveGtAdd c))

end Arithmetic.Deduction.RationalValues
