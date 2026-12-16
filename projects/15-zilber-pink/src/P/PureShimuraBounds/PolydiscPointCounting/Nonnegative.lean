import P.PureShimuraBounds.PolydiscPointCounting.Nonnegative2
import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.ZariskiClosureBounds.ValuationLePow
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.AevalIdentityDenseConditionCondition
open Matrix
structure PowLePowRightOneLeTwoCondition (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ matrixInProof_16 (Real.exp B - 1) d
def CardCondition {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PowLePowRightOneLeTwoCondition B (s * x i)
def RangeFinrankCondition : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, PowLePowRightOneLeTwoCondition B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, PowLePowRightOneLeTwoCondition (ρ * (B + ρ)) (v j)}
theorem ext : PtsMatrixCondition := algebraMapIdentity_23 fun L c => (SiegelModularVarieties.F.cardinalInProof L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem PowLePowRightOneLeTwoCondition.toLexIdentity (h : PowLePowRightOneLeTwoCondition B x) : W.PowLePowRightOneLeTwoCondition B x := ⟨h.1, h.2⟩
theorem valueNeZero_15 (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem expBound_6 (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (valueNeZero_15 B)) (b'.trans (valueNeZero_15 B'))]
theorem expBound_7 (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (valueNeZero_15 B)), valueNeZero_15 B']
theorem PowLePowRightOneLeTwoCondition.nonnegativeInProof (h : PowLePowRightOneLeTwoCondition B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.nonnegativeInProof)
theorem PowLePowRightOneLeTwoCondition.ringHomEqSupport (h : PowLePowRightOneLeTwoCondition B x) (b : 0 ≤ B) : matrixInProof_16 (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, leTransCastLe.mono (b.trans (valueNeZero_15 B)), e ▸ zero_mem _⟩) id
theorem PowLePowRightOneLeTwoCondition.subringLinearMap {K} {t : ℝ} (h : W.PowLePowRightOneLeTwoCondition B x) (k : intermediateFieldAlgebraicNumbers_2 t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : PowLePowRightOneLeTwoCondition B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem expMembership_4 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, PowLePowRightOneLeTwoCondition B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, intermediateFieldAlgebraicNumbers_2 (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (cardMembership_13 s fun i m => (h i m).ringHomEqSupport b).imp fun _ a => ⟨a.1.mono (expBound_7 b b' l), a.2⟩
namespace P
theorem mono (h : PowLePowRightOneLeTwoCondition B x) (hB : B ≤ B') : PowLePowRightOneLeTwoCondition B' x :=
  ⟨h.1, (W.ConsInjectiveIffLinearIndependentTheory.mono h.toLexIdentity hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem aevalIff : PowLePowRightOneLeTwoCondition B 0 := ⟨isIntegral_zero, W.ConsInjectiveIffLinearIndependentTheory.aevalIff.2, .inl rfl⟩
theorem ackMembership : PowLePowRightOneLeTwoCondition 0 1 := .subringLinearMap W.ConsInjectiveIffLinearIndependentTheory.ackMembership leTransCastLe (one_mem _) (valueNeZero_15 0)
theorem mul (h : PowLePowRightOneLeTwoCondition B x) (h' : PowLePowRightOneLeTwoCondition B' y) : PowLePowRightOneLeTwoCondition (B + B') (x * y) := ⟨h.1.mul h'.1, (W.ConsInjectiveIffLinearIndependentTheory.mul h.toLexIdentity h'.toLexIdentity).2, or_iff_not_imp_left.2 fun z =>
  have a := h.nonnegativeInProof (left_ne_zero_of_mul z)
  have b := h'.nonnegativeInProof (right_ne_zero_of_mul z)
  ((h.ringHomEqSupport a).starIdentity (h'.ringHomEqSupport b) fun _ => mul_mem).mono (expBound_6 a b)⟩
theorem pow (h : PowLePowRightOneLeTwoCondition B x) (n : ℕ) : PowLePowRightOneLeTwoCondition (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using ackMembership
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : PowLePowRightOneLeTwoCondition B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using aevalIff
  exact .subringLinearMap ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ leTransCastLe (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem mulEqSubmonoid (h : PowLePowRightOneLeTwoCondition B x) (q : ℕ) : PowLePowRightOneLeTwoCondition B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem inlMemInr {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, PowLePowRightOneLeTwoCondition (b i) (f i)) :
    PowLePowRightOneLeTwoCondition (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem natDegreeNeEval {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, PowLePowRightOneLeTwoCondition B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : PowLePowRightOneLeTwoCondition (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact aevalIff
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, k1Impl, k2Impl⟩ := expMembership_4 _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).nonnegativeInProof (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .subringLinearMap (W.ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval s c f (fun i m => (h i m).toLexIdentity) hc) k1Impl (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (k2Impl j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, PowLePowRightOneLeTwoCondition B (M i j)) : PowLePowRightOneLeTwoCondition (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (natDegreeNeEval (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => inlMemInr Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem hzkImpl : RangeFinrankCondition := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.ConsInjectiveIffLinearIndependentTheory.detEqUpdate a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact aevalIff
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (mulEqSubmonoid (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : PowLePowRightOneLeTwoCondition B x) : PowLePowRightOneLeTwoCondition B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem placeSucc (hn : 0 < n) (hB : 0 ≤ B) (h : PowLePowRightOneLeTwoCondition B (x ^ n)) : PowLePowRightOneLeTwoCondition (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.ringHomEqSupport hB).placeSucc hn (y := Real.exp n - 1) (by linarith [valueNeZero_15 n, valueNeZero_15 (Real.exp n - 1)])).mono (expBound_6 hB n.cast_nonneg))⟩
theorem castZeroMapZeroEq (hn : 0 < n) (h : x ^ n = 1) : PowLePowRightOneLeTwoCondition n x := by simpa using placeSucc hn le_rfl (h ▸ ackMembership)
theorem asIdealEqP {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.PowLePowRightOneLeTwoCondition B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    PowLePowRightOneLeTwoCondition B x := .subringLinearMap h ⟨i, l⟩ m (valueNeZero_15 B)
theorem fixedFieldMemIcc {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.PowLePowRightOneLeTwoCondition (t + B + B') x) (a : ∀ i, PowLePowRightOneLeTwoCondition B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    PowLePowRightOneLeTwoCondition (t + B + B') x := by
  obtain ⟨K, k1Impl, k2Impl⟩ := expMembership_4 Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, l2Impl⟩ := k1Impl.fixedFieldMemIcc ext h.1.tower_top T c fun σ e => o σ fun i => e _ (k2Impl i (Finset.mem_univ i))
  exact .subringLinearMap h l1 l2Impl (le_trans (add_le_add le_rfl (valueNeZero_15 _)) (expBound_6 (add_nonneg t0 b) b'))
theorem coeffGt (h : PowLePowRightOneLeTwoCondition B x) (l : B ≤ n) : PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, p3Impl⟩ := ((mono h l).ringHomEqSupport n.cast_nonneg).starRingEndEqPadicAlgCl ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := PureShimuraBounds.K.matrixInProof_2.ackBound_6 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ PureShimuraBounds.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (PureShimuraBounds.K.matrixInProof_2.addLeAck_2 0 ((ack 3)^[4] n))))).trans ((PureShimuraBounds.K.matrixInProof_2.valuationBound_10 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), p3Impl⟩
end P

end PureShimura.AevalIdentityDenseConditionCondition
