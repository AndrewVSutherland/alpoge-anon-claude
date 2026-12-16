import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Nonnegative
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def aevalMemSubmodule_2 (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def idealMvPowerSeries (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem unfoldExacts_5 (a : castAddInProof_2 G c (-c)) (k : ℕ) : castAddInProof_2 G (idealMvPowerSeries c k) (-idealMvPowerSeries c k) := by
  unfold idealMvPowerSeries
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [castAddInProof_2]]
theorem commuteInProof_27 (e : Commute u c) (k : ℕ) : Commute u (idealMvPowerSeries c k) := by
  unfold idealMvPowerSeries
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def submoduleMatrix_23 (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem commuteInProof_55 (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem smulNeZero (a : castAddInProof_2 G c (-c)) (x : Fin d → ℝ) : castAddInProof_2 G (ev c x) (ev (-c) x) := castAddInProof_2.mprInProof fun k => (a.pow k).smul _
omit [NeZero d] in
theorem traceIdentity_58 (x y : Fin d → ℝ) : x ⬝ᵥ aevalMemSubmodule_2 c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, aevalMemSubmodule_2, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : submoduleMatrix_23 c)
include y
theorem submoduleMatrix_23.evalIffAeval_2 (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem submoduleMatrix_23.dEqSingle (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (commuteInProof_55 (Commute.refl c) _).symm, y.evalIffAeval_2]
variable (h : RangeIsAlgClosedCondition G) (a : castAddInProof_2 G c (-c))
include h a
theorem submoduleMatrix_23.aevalMemSubmodule_2 : RangeIsAlgClosedCondition (aevalMemSubmodule_2 c) ∧ castAddInProof_2 (aevalMemSubmodule_2 c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.dEqSingle ((Commute.refl c).mul_left (commuteInProof_55 (Commute.refl c) x).symm), ← mulVec_mulVec, y.evalIffAeval_2]
  refine ⟨⟨Matrix.ext fun k l => h.traceEqCoeffGt (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.evalIffAeval_2 x, h.aevalIdentity_26 (smulNeZero a x) ((traceIdentity_58 x x).symm.trans_le k), zero_mulVec]
  · rw [existsNeZeroInjective (_ * _), existsNeZeroInjective (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, traceIdentity_58, traceIdentity_58, e, h.nIdentity_34 (smulNeZero a _) ((e _).symm ▸ a.mul (smulNeZero a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem submoduleMatrix_23.endInProof_2 (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.aevalIdentity_26 (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := smulNeZero a (D *ᵥ Pi.single 0 1); rwa [← y.dEqSingle e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem submoduleMatrix_23.zMemSubmodule (e : Commute u c) (s : u * u = -1) : castAddInProof_2 G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • idealMvPowerSeries c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.dEqSingle e⟩
  have o := h.zMemSubmodule (smulNeZero a x) (commuteInProof_55 e.neg_right x).symm s
  refine ⟨o ▸ smulNeZero a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold idealMvPowerSeries
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem powMemSubmodule_6 (k : Fin d) : submoduleInProof_28 G (c ^ k.1) (T ^ d) :=
  (((h.mvPowerSeriesDvdDiagonal a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem submoduleInProof_514 (k : Fin d) : submoduleInProof_28 G (idealMvPowerSeries c k) (T ^ d) := by
  unfold idealMvPowerSeries
  split_ifs
  exacts [powMemSubmodule_6 h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.nonnegativeInProof x)]
theorem submoduleMatrix_23.existsNeZeroInjective {E s : ℝ} (o : submoduleInProof_28 G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := powMemSubmodule_6 h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← CommuteTraceTheory.existsNeZeroInjective, ← CommuteTraceTheory.existsNeZeroInjective] at this
    exact this.trans (by gcongr)
  nlinarith [h.existsNeZeroInjective o i j, this i, this j]
theorem submoduleMatrix_23.addNotMemInsert (T2Impl : 2 ≤ T) (natDegreeLeIffCoeffEqZeroCoeffEq : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    RangeIsAlgClosedCondition (-(CommuteTraceTheory.aevalMemSubmodule_2 c * (∑ k, (z k : ℝ) • idealMvPowerSeries c k) * u)) ∧ ∀ i j, |(CommuteTraceTheory.aevalMemSubmodule_2 c * ∑ k, (z k : ℝ) • idealMvPowerSeries c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.aevalMemSubmodule_2 h a
  obtain ⟨o, x, hx⟩ := y.zMemSubmodule h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := submoduleInProof_514 h a T1 t
  have g := fun {M s} o s0 => y.existsNeZeroInjective (M := M) (s := s) h a T1 t o s0 ((by simp [CommuteTraceTheory.aevalMemSubmodule_2] : _ = (d : ℝ)).trans_le (natDegreeLeIffCoeffEqZeroCoeffEq.trans l))
  generalize T ^ d = E at l b g
  generalize CommuteTraceTheory.aevalMemSubmodule_2 c = G at *
  have E2 := T2Impl.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • idealMvPowerSeries c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • idealMvPowerSeries c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have smImpl : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (natDegreeLeIffCoeffEqZeroCoeffEq.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (castAddInProof_2.mprInProof fun k : Fin d => (unfoldExacts_5 a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (commuteInProof_27 e k).smul_right _).eq]
    simp
  · have := smImpl (fun k => v ⬝ᵥ (G * (idealMvPowerSeries c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.polynomialEqMatrix _ _).trans (by linarith [(b k).mul (RangeIsAlgClosedCondition.topEqAlg o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := smImpl (fun k => (G * idealMvPowerSeries c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (RangeIsAlgClosedCondition.topEqAlg o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end PureShimura.FixedLocusForms.CommuteTraceTheory
