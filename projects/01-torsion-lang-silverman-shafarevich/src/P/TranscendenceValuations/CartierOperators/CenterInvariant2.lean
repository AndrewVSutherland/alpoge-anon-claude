import P.TranscendenceValuations.ReductionModPrimes.MemRestrictTotalDegreeBas
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP
open Submodule MvPolynomial mvPowerSeries_3 Filter
noncomputable section
variable {ν : matrixInProof_2} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : mvPowerSeries_3 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
  {p : ℕ} {C : R →+ R}
variable (S) in
def algebraMapAddApply (α : Fin ν.κ → ℕ) : R := ∏ i, algebraMap Y R (S.y i) ^ α i
theorem addEqMul_81 (α β : Fin ν.κ → ℕ) : algebraMapAddApply S (α + β) = algebraMapAddApply S α * algebraMapAddApply S β := by simp only [algebraMapAddApply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
theorem sumMembership_67 (α : Fin ν.κ → ℕ) : algebraMapAddApply S α ∈ S.P ^ ∑ i, α i := prodMemDep_2 fun i => pow_mem_pow _ (algebraMapMembership_23 i) _
structure PosLinMonLinData (S : mvPowerSeries_3 ν Ω Y R) (p : ℕ) (C : R →+ R) : Prop where
  pos : 0 < p
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ (c : Ω) α, (∀ i, α i < p) → C (c • algebraMapAddApply S α) ∈ (1 : Submodule Ω R) ∧ ((∃ i, α i + 1 ≠ p) → C (c • algebraMapAddApply S α) = 0)
  one : ∃ c : Ω, C (c • algebraMapAddApply S fun _ => p - 1) = 1
  tr : ∀ g, algebraMapTrace Y (C g) = C (algebraMapTrace Y g)
  tau : ∀ g, S.τ (C g) = C (S.τ g)
theorem isAdicCompleteIdeal (charPOfInjectiveAlgebraMapAlgebra : DetConditionCharPCondition) (differentiableAtEqToP : DetCondition_2) (isMaximalIffAlgebraMap : MapsToBallCondition) [CharP k p] [PerfectField k] (hp : p.Prime) (h : S.SubringLamCondition k) (c : GenLinMonPerfectFieldData p S.z C) :
    PosLinMonLinData S p C := by
  obtain ⟨⟨D₀, f₀⟩, ⟨D₁, f₁⟩, D, f, j, e⟩ := h.fr
  obtain ⟨C₀, c₀⟩ := charPOfInjectiveAlgebraMapAlgebra p k Ω _ _ _ hp f₀
  obtain ⟨C₁, c₁⟩ := charPOfInjectiveAlgebraMapAlgebra p k Y _ _ _ hp f₁
  obtain ⟨C', c', q⟩ := differentiableAtEqToP p k R _ _ _ hp f C _ c j
  have := h.tow.1
  have := charP_of_injective_algebraMap (algebraMap k Y).injective p
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have m : ∀ (β : Fin ν.q → Fin p) (α : Fin ν.κ → Fin p), C ((∏ i, S.t i ^ (β i).1) • algebraMapAddApply S fun i => α i) =
      if (∀ i, (β i).1 + 1 = p) ∧ ∀ i, (α i).1 + 1 = p then 1 else 0 := fun β α => by
    simpa only [Fintype.prod_sum_type, Sum.forall, Sum.elim_inl, Sum.elim_inr, z, Function.comp_apply, algebraMapAddApply, Algebra.smul_def, map_prod,
      map_pow, IsScalarTower.algebraMap_apply Ω Y R] using c.mon (Sum.elim β α)
  have l : p - 1 < p := Nat.sub_lt hp.pos one_pos
  refine ⟨hp.pos, c.lin, fun a α b => ?_, ⟨_, (m (fun _ => ⟨_, l⟩) fun _ => ⟨_, l⟩).trans (if_pos ⟨fun _ => Nat.sub_add_cancel hp.pos,
    fun _ => Nat.sub_add_cancel hp.pos⟩)⟩, fun g => ?_, fun g => ?_⟩
  · obtain ⟨s, rfl⟩ := c₀.gen a
    have := fun β => m β fun i => ⟨_, b i⟩
    simp only [Finset.sum_smul, map_sum, mul_smul, Algebra.smul_def (s _ ^ p), map_pow, c.lin, this]
    exact ⟨sum_mem fun β _ => by split_ifs <;> simp, fun ⟨i, n⟩ => Finset.sum_eq_zero fun β _ => by
      rw [if_neg fun r => n (r.2 i), mul_zero]⟩
  · obtain ⟨a, b⟩ := isMaximalIffAlgebraMap p Y R _ (algebraMap Y R) _ C₁ C hp c₁ c
    rw [algebraMapTrace, algebraMapTrace, ← algebraMapEqTrace, ← algebraMapEqTrace, a, b]
  · rw [e, e, ← (isMaximalIffAlgebraMap p R R _ S.φ _ C C' hp c c').2, div_eq_of_eq_mul j ((congrArg C (div_mul_cancel₀ g j)).symm.trans (q _))]
namespace PosLinMonLinData
variable (c : PosLinMonLinData S p C)
include c
theorem natDegreeBound (a : Ω) (α) : C (a • algebraMapAddApply S α) = algebraMapAddApply S (fun i => α i / p) * C (a • algebraMapAddApply S fun i => α i % p) := by
  rw [← c.lin, mul_smul_comm]
  simp only [algebraMapAddApply, ← Finset.prod_pow, ← pow_mul, ← Finset.prod_mul_distrib, ← pow_add, Nat.div_add_mod']
theorem P (m : g ∈ S.P ^ j) (l : j + (ν.κ + 1) ≤ p * (i + (ν.κ + 1))) : C g ∈ S.P ^ i := by
  obtain ⟨Q, d, rfl⟩ := totalDegreeEqG m
  rw [aeval_def, eval₂_eq', map_sum]
  refine sum_mem fun α q => ?_
  rw [← Algebra.smul_def]
  refine (congrArg (· ∈ _) (c.natDegreeBound _ α)).mpr ?_
  obtain ⟨u, v⟩ := c.mon (Q.coeff α) (fun i => α i % p) fun i => Nat.mod_lt _ c.pos
  by_cases w : ∃ i, α i % p + 1 ≠ p
  · rw [v w, mul_zero]; exact zero_mem _
  refine toSubmoduleBound_2 ?_ ((mul_one (S.P ^ _)).le (mul_mem_mul (sumMembership_67 _) u))
  have := Finset.sum_congr (s₁ := .univ) rfl fun i _ => (congrArg (· + 1) (Nat.div_add_mod (α i) p)).symm.trans
    (congrArg (p * (α i / p) + ·) (not_not.1 (not_exists.1 w i)))
  have t := ((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree q)).trans d
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at this
  exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left (a := p) (by nlinarith))
theorem Tn (n a : ℕ) (g : R) : C (S.Tn n (a * p) g) = S.Tn n a (C g) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [mvPowerSeries_3.Tn, T, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← c.tau, pow_mul, c.lin, mul_right_comm a p, ih]
variable (h : S.SubringLamCondition k)
include h
theorem centerInvariant (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (l : ν.D * (i + 2 * ν.d) < p) : ∃ θ ∈ S.V ^ (ν.κ * (p - 1) + ν.D * (i + 2 * ν.d)),
    ∀ a : Ω, C (a • (ρ * θ)) = C (a • algebraMapAddApply S fun _ => p - 1) := by
  obtain ⟨N, q, n, r⟩ := h.fderivEqZero m z
  obtain ⟨θ, t, r⟩ := r 1 0 fun l => by rw [one_mul, zero_add]; exact h.algebraicIndependentEqZero (h.bas.2.2 l)
  obtain ⟨Q, d, rfl⟩ := totalDegreeEqG q
  obtain ⟨α, s⟩ := support_nonempty.2 (fun e : Q = 0 => n (by rw [e, map_zero]))
  have b : ∀ α ∈ Q.support, ∀ i, α i < p := fun α s i => ((monomial_le_degreeOf i s).trans ((degreeOf_le_totalDegree Q i).trans d)).trans_lt l
  refine ⟨(Q.coeff α)⁻¹ • (algebraMapAddApply S (fun i => p - 1 - α i) * θ), smul_mem _ _ (h.mul (pow_le_pow_left' h.spanLeLinLe _ (sumMembership_67 _)) t (Nat.add_le_add_right
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.sub_le _ _).trans_eq (by simp)) _)), fun a => ?_⟩
  rw [mul_smul_comm, mul_left_comm, ← r, mul_one, aeval_def, eval₂_eq', Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, map_sum,
    Finset.sum_eq_single_of_mem α s fun β s' n => ?_] <;> rw [← Algebra.smul_def, mul_smul_comm]
  · rw [inv_smul_smul₀ (mem_support_iff.1 s)]
    exact congrArg (C <| a • ·) ((addEqMul_81 _ α).symm.trans (congrArg _ (funext fun i => Nat.sub_add_cancel (Nat.le_sub_one_of_lt (b α s i)))))
  · obtain ⟨i, n⟩ := DFunLike.ne_iff.1 n
    rw [smul_smul, smul_smul]
    refine (congrArg (C <| _ • ·) (addEqMul_81 _ β).symm).trans ((c.natDegreeBound _ _).trans (mul_eq_zero_of_right _ ((c.mon _ _ fun i =>
      Nat.mod_lt _ c.pos).2 ⟨i, ?_⟩)))
    have := b α s i
    have := b β s' i
    show (p - 1 - α i + β i) % p + 1 ≠ p
    obtain u | u := lt_or_ge (p - 1 - α i + β i) p
    · rw [Nat.mod_eq_of_lt u]; omega
    · rw [Nat.mod_eq_sub_mod u, Nat.mod_eq_of_lt (by omega)]; omega
variable (f : S.FullImpl a n e)
include f
theorem finrankBound_4 (l : ν.D * (e + (a + ν.c + 1) + 2 * ν.d) + e + (a + ν.c + 1) < p) (m : g ∈ S.V ^ (a * p - (ν.κ + 1))) : C g ∈ S.E n a := by
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := h.fderivEqZero (one_le.1 (pow_zero _).ge) one_ne_zero
  generalize ν.D * (0 + 2 * ν.d) = e₀ at n1 toNNRealSubmodule
  have q := Nat.lt_pow_self (n := e₀ * (p * p)) h.two
  obtain ⟨r, hr⟩ : ∃ r, r = e₀ * (p * p) := ⟨_, rfl⟩
  rw [show ν.δ ^ _ = ν.δ ^ r by rw [hr]] at q
  clear hr
  obtain ⟨u, u1, primrecGtUnpair⟩ := h.mulNeZero_4 (n := r) (j := a + ν.c + 1) (pow_ne_zero (p * p) n2Impl) (by omega)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le f.le
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
  have k1Impl : e₀ * ((p + 1) * (p + 1)) + ν.c * ν.δ ^ r + (ν.κ + 1) ≤ (ν.κ + 1 + a + ν.c + 1) * ν.δ ^ r := by
    linarith [Nat.le_mul_of_pos_right (ν.κ + 1) (Nat.zero_lt_of_lt q), Nat.zero_le (a * ν.δ ^ r)]
  have w := h.powMembership_46 f (by omega) k1Impl (h.mul ((pow_mul S.V _ _).ge
    (pow_mem_pow _ (pow_le_pow_left' h.spanLeLinLe _ n1) ((p + 1) * (p + 1)))) u1 le_rfl)
  obtain ⟨θ, t1, t2⟩ := c.centerInvariant h (i := e + (ν.κ + 1 + a + ν.c + 1)) (Submodule.mul_induction_on (C := (Δ * · ∈ _)) w
    (fun x b y d => by rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by
      simpa only [mul_add] using add_mem b d) (mul_ne_zero d2 primrecGtUnpair) (by omega)
  obtain ⟨t, t3Impl⟩ := c.one
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show ν.κ + 1 + a + ν.c + 1 ≤ (ν.κ + 1 + a) * (p + 1) * (p + 1) from
    ((Nat.le_add_left _ _).trans l.le).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [show (ν.κ + 1 + a) * (p + 1) - (ν.κ + 1) = (ν.κ + 1 + a) * p + a from Nat.sub_eq_of_eq_add (by ring)] at m
  have v := h.mul (h.submoduleMemPow_2 (n := r) (smul_mem _ t (h.mul (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ m (p + 1))) d1 le_rfl) t1
    (n := j) (by rw [Nat.add_sub_cancel]; linarith [Nat.zero_le ν.κ])))) u1 le_rfl
  have e1 := h.submoduleEqMul_3 r (ν.κ + 1 + a + ν.c + 1) j (t • (g ^ (p + 1) * Δ * θ)) (N ^ ((p + 1) * (p + 1)) * u)
  rw [← hj, mul_left_comm, pow_mul] at e1
  generalize S.submoduleInProof_4 r j _ * u = θ' at v e1
  have e2 := congrArg (fun x => C (C x)) e1
  simp only [c.Tn, c.lin] at e2
  rw [← mul_one g, ← t3Impl, ← t2, ← c.lin, mul_smul_comm, mul_right_comm Δ, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc,
    pow_mul N, ← e2]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show e₀ + (ν.κ + 1) ≤ (ν.κ + 1 + a) * ν.δ ^ r by
    linarith [Nat.zero_le (ν.κ * e₀), Nat.mul_le_mul (Nat.le_add_right (ν.κ + 1) a) (show e₀ + 1 ≤ ν.δ ^ r from
      (Nat.le_mul_of_pos_right e₀ (by positivity)).trans_lt q)])
  obtain ⟨η, y1Impl, y2⟩ := toNNRealSubmodule (C (C θ')) s fun l => by
    rw [mul_comm, ← c.lin, ← c.lin, c.tr, c.tr, ← pow_mul]
    refine c.P (j := (p + 1) * (s + ν.d) + p * (ν.κ + 1)) (c.P (h.algebraicIndependentEqZero (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ (h.bas.2.2 l) _)) v
      le_rfl)) ?_) (le_of_eq (by ring))
    linarith [congr($hj * ν.δ ^ r), congr($hs * ((p + 1) * (p + 1)))]
  simpa only [y2, one_mul, Nat.sub_self, pow_zero] using h.powMembership_46 f le_rfl (r := r) (by omega) y1Impl
theorem gEqInl {r b : ℕ} (l : ν.D * (i * ν.δ ^ r + 2 * ν.d) + i * ν.δ ^ r < p) (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (u : a ≤ j) (u' : a ≤ b)
    (q : j + i = b * p) (w : g ∈ S.E r b) : ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • algebraMapAddApply S fun _ => p - 1) * g := by
  have o : ∀ {i j b ρ g}, ν.D * (i + 2 * ν.d) + i < p → ρ ∈ S.V ^ i → ρ ≠ 0 → a ≤ j → a ≤ b → j + i = b * p → g ∈ S.V ^ (b - (ν.κ + 1)) →
      ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • algebraMapAddApply S fun _ => p - 1) * g := fun {i j b ρ g} l m z u u' q w => by
    obtain ⟨θ, t1, t2⟩ := c.centerInvariant h m z (by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (f.le.trans u')
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
    exact ⟨_, h.powBoundInProof_877 f u (by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]; nlinarith) (h.mul ((pow_mul S.V _ _).ge
      (pow_mem_pow _ w (p + 1))) t1 le_rfl), fun t => by rw [mul_left_comm, ← mul_smul_comm, c.lin, t2, mul_comm]⟩
  induction r generalizing i j b ρ g with
  | zero => exact o (by simpa using l) m z u u' q w
  | succ r ih =>
    obtain ⟨g₁, w₁, _, ⟨g₂, w₂, rfl⟩, rfl⟩ := mem_sup.1 w
    have := Nat.le_mul_of_pos_right i (pow_pos (two_pos.trans_le h.two) (r + 1))
    obtain ⟨θ₁, s₁, t₁⟩ := o (by nlinarith) m z u u' q w₁
    obtain ⟨θ₂, s₂, t₂⟩ := ih (j := j * ν.δ) (by rwa [mul_assoc, ← pow_succ']) (h.lamMemPow m) (mul_ne_zero (pow_ne_zero _ h.mNePolynomial.1)
      ((_root_.map_ne_zero _).2 z)) (by nlinarith [h.two]) (by nlinarith [h.two]) (by rw [← add_mul, q, mul_right_comm]) w₂
    refine ⟨_, add_mem s₁ (h.powMembership_38 f u s₂), fun t => ?_⟩
    obtain ⟨x, y⟩ := mem_one.1 (c.mon t (fun _ => p - 1) fun _ => Nat.sub_lt c.pos one_pos).1
    rw [mul_add, smul_add, map_add, t₁, mul_add, ← h.lamEqMul j i, q, ← map_smul]
    exact congrArg _ ((c.Tn 1 b _).trans (by rw [t₂, ← y, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl))
end PosLinMonLinData
theorem totalDegreeEqAeval (charPOfInjectiveAlgebraMapAlgebra : DetConditionCharPCondition) (differentiableAtEqToP : DetCondition_2) (isMaximalIffAlgebraMap : MapsToBallCondition) : MvPolynomialAnalyticOnNhdCondition := fun ν a n e => ((eventually_gt_atTop _).and (eventually_gt_atTop
    (ν.D * (e * ν.δ ^ n + 2 * ν.d) + e * ν.δ ^ n))).mono fun p l hp k _ _ _ Ω Y R _ _ _ _ _ _ _ _ _ S h f C c => by
  replace c := isAdicCompleteIdeal charPOfInjectiveAlgebraMapAlgebra differentiableAtEqToP isMaximalIffAlgebraMap hp h c
  refine ⟨fun g => c.finrankBound_4 h f l.1, fun g w => ?_⟩
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  have := f.le
  obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (show a + e ≤ a * p by nlinarith [l.1, Nat.zero_le (ν.D * (e + (a + ν.c + 1) + 2 * ν.d))])
  obtain ⟨θ, s, t⟩ := c.gEqInl h f l.2 d1 d2 (a.le_add_right j) le_rfl (by omega) w
  exact ⟨_, Submodule.mul_induction_on (C := (Δ * · ∈ _)) s (fun x b y d => by
    rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by simpa only [mul_add] using add_mem b d, t⟩
end
end UniformBoundedness.ReductionModP
