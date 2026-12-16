import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PderivAddOneLeExp
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.FiniteDimensionalCardInjAckData.H
export PureShimura.AevalIdentityDenseConditionCondition (PowLePowRightOneLeTwoCondition CardCondition RangeFinrankCondition SubmoduleMvPolynomialCondition subringInProof_5 MvPolynomialCardCondition CardConditionSpanBoundCondition CastTraceCondition ContainsSpecialLinearCardCondition_2 PosDefSubmoduleCondition BtImpl ModelEmbZetaZetaData MvPolynomialMemEvalIsPrimeData IntermediateFieldAevalIffCondition IsHomogeneousAdjoinCondition SubmonoidEndIntermediateField ContainsSpecialLinearSubmonoidEnd FamImpl NumberFieldGeneralPositionCondition DetSubmonoidEndCondition AddSubgroupFamCondition AddSubgroupLinearIndependent)
open MvPolynomial Matrix W W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A InvariantKernel.SubringMvPolynomialCarrier
variable {A κ ι : Type} {β β' : ℝ} {d d' : ℕ}
theorem cardInProof_24 (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, PowLePowRightOneLeTwoCondition β (f i)) (c : s.card ≤ Real.exp β') : PowLePowRightOneLeTwoCondition (β' + β) (∑ i ∈ s, f i) := by
  simpa using AevalIdentityDenseConditionCondition.P.natDegreeNeEval s 1 f h (by simpa using c)
theorem subEqAddNegCard {x y : ℂ} (a : PowLePowRightOneLeTwoCondition β x) (b : PowLePowRightOneLeTwoCondition β y) : PowLePowRightOneLeTwoCondition (2 + β) (x - y) := by
  have := cardInProof_24 (β := β) (β' := 2) Finset.univ (f := fun c : Bool => cond c x ((-1) ^ 1 * y))
    (fun i _ => by cases i; exacts [AevalIdentityDenseConditionCondition.P.mulEqSubmonoid b 1, a]) (by simpa using ex 2)
  simpa [sub_eq_add_neg] using this
theorem cardConditionCard_2 {σ τ : Type} [Fintype ι] [Nonempty ι] {t : σ → ℂ} (t0 : t ≠ 0) {u : ι → τ → ℂ} (h : ∀ q, CardCondition β (Sum.elim t (u q))) :
    CardCondition (Fintype.card ι + Fintype.card ι * β) (Sum.elim t (∑ q, u q)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  replace hi : t i ≠ 0 := hi
  choose s s0 s1 using fun q => (h q).2
  have k : ∀ q x, PowLePowRightOneLeTwoCondition β (s q * x) → PowLePowRightOneLeTwoCondition (Fintype.card ι * β) ((∏ q, s q * t i) / t i * x) := fun q x hx => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_right_comm, mul_div_cancel_right₀ _ hi, mul_right_comm]
    refine AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.mul hx (AevalIdentityDenseConditionCondition.P.inlMemInr _ _ (fun _ => β) fun q _ => s1 q (.inl i))) (le_of_eq ?_)
    rw [Finset.add_sum_erase _ (fun _ => β) (Finset.mem_univ q)]
    simp
  refine ⟨fun e => hi (congrFun e (.inl i)), _, div_ne_zero ((Finset.prod_ne_zero_iff (s := .univ)).2 fun q _ => mul_ne_zero (s0 q) hi) hi, ?_⟩
  rintro (j | j)
  · exact AevalIdentityDenseConditionCondition.P.mono (k (Classical.arbitrary ι) _ (s1 _ (.inl j))) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Sum.elim_inr, Finset.sum_apply, Finset.mul_sum]
    exact cardInProof_24 _ (fun q _ => k q _ (s1 q (.inr j))) (ex _)
theorem cardConditionGtPow {σ τ : Type} {t t' : σ → ℂ} (t0 : t ≠ 0) (t1 : t' ≠ 0) {u : τ → ℂ} {J : ℂ} (J0Impl : J ≠ 0) (k : ℕ)
    (h : CardCondition β (Sum.elim (fun i => t' i ^ k) u)) (h' : CardCondition β' (Sum.elim t' (J • t))) :
    CardCondition (β + k * β') (Sum.elim (fun i => t i ^ k) fun j => u j / J ^ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 t1
  obtain ⟨-, s, s0, s1⟩ := h
  obtain ⟨-, r, tendstoGtAtTop, r1⟩ := h'
  refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), s * (t' i' * r * J) ^ k,
    mul_ne_zero s0 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hi' tendstoGtAtTop) J0Impl)), ?_⟩
  rintro (j | j)
  · convert AevalIdentityDenseConditionCondition.P.mul (s1 (.inl i')) (AevalIdentityDenseConditionCondition.P.pow (r1 (.inr j)) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  · convert AevalIdentityDenseConditionCondition.P.mul (s1 (.inr j)) (AevalIdentityDenseConditionCondition.P.pow (r1 (.inl i')) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow]
    field_simp

def submoduleInProof_32 (β : ℝ) (d : ℕ) (P : MvPolynomial κ ℂ) : Prop := P.IsHomogeneous d ∧ ∀ (b : ℝ) x, (∀ i, PowLePowRightOneLeTwoCondition b (x i)) → PowLePowRightOneLeTwoCondition (β + d * b) (eval x P)
variable {P P' : MvPolynomial κ ℂ}
theorem submoduleInProof_32.mono (h : submoduleInProof_32 β d P) (l : β ≤ β') : submoduleInProof_32 β' d P := by
  exact ⟨h.1, fun b x hx => AevalIdentityDenseConditionCondition.P.mono (h.2 b x hx) (by linarith)⟩
theorem submoduleInProof_32.pow (h : submoduleInProof_32 β d P) (n : ℕ) : submoduleInProof_32 (n * β) (n * d) (P ^ n) := by
  refine ⟨mul_comm d n ▸ h.1.pow n, fun b x hx => ?_⟩
  rw [map_pow]
  exact AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.pow (h.2 b x hx) n) (le_of_eq (by push_cast; ring))
theorem submoduleInProof_427 [Fintype ι] {u : ι → MvPolynomial κ ℂ} (h : ∀ i, submoduleInProof_32 0 d (u i)) {c : ι → ℂ} (hc : ∀ i, PowLePowRightOneLeTwoCondition β (c i))
    (l : Fintype.card ι ≤ Real.exp β') : submoduleInProof_32 (β' + β) d (∑ i, c i • u i) := by
  refine ⟨(homogeneousSubmodule κ ℂ d).sum_mem fun i _ => Submodule.smul_mem _ _ (h i).1, fun b x hx => ?_⟩
  simp only [map_sum, smul_eval]
  exact AevalIdentityDenseConditionCondition.P.mono (cardInProof_24 _ (fun i _ => AevalIdentityDenseConditionCondition.P.mul (hc i) ((h i).2 b x hx)) l) (le_of_eq (by ring))
variable [Fintype κ]
theorem submoduleInProof_357 [DecidableEq κ] (μ : IntermediateFieldBaseSubmoduleSum κ d) : submoduleInProof_32 0 d (finsuppAntidiagIffDegree μ) := by
  refine ⟨isHomogeneousInProof_5 μ, fun b x hx => ?_⟩
  rw [finsuppAntidiagIffDegree, eval_monomial, one_mul, Finsupp.prod_pow]
  refine AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.inlMemInr _ _ (fun o => μ.1 o * b) fun o _ => AevalIdentityDenseConditionCondition.P.pow (hx o) _) ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, sumEqProd_3, zero_add]
theorem submoduleCard_7 (h : P.IsHomogeneous d) (c : ∀ μ, PowLePowRightOneLeTwoCondition β (P.coeff μ)) : submoduleInProof_32 (Fintype.card κ * d + β) d P := by
  classical
  obtain ⟨v, rfl⟩ := fIdentity_19 h
  refine submoduleInProof_427 submoduleInProof_357 (fun μ => ?_) ?_
  · convert c μ.1
    rw [G, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_) (by simp)]
    · simp [finsuppAntidiagIffDegree]
    · rw [finsuppAntidiagIffDegree, coeff_smul, coeff_monomial, ite_eq_right fun e => hν (Subtype.ext e), smul_zero]
  · rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast cardBound_40 κ d) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)

theorem valueEqZero_11 {Y : Set A} {z : A → κ → ℂ} {e Δ Q m ρ : ℕ} {B : ℝ} (h : subringInProof_5 Y 1 z e Δ Q B) (constantZeroImpl : 0 ≤ B) (b0Impl : 0 ≤ β) (hQ : d' + d ≤ Q)
    {E : Fin m → MvPolynomial κ ℂ} (hE : ∀ j, submoduleInProof_32 β d (E j)) (hρ : (m + 1) * (Δ * (d' + 1) ^ e) ≤ ρ) :
    ∃ N ≤ ρ, ∃ R : Fin N → Fin m → MvPolynomial κ ℂ, (∀ t j, submoduleInProof_32 (ρ + ρ * (2 + (β + Q * B) + ρ)) d' (R t j)) ∧
      (∀ t i j, ∀ y ∈ Y, eval (z y) (R t i * E j - R t j * E i) = 0) ∧ ∀ R' : Fin m → MvPolynomial κ ℂ,
        (∀ j, (R' j).IsHomogeneous d') → (∀ i j, ∀ y ∈ Y, eval (z y) (R' i * E j - R' j * E i) = 0) →
          ∃ c : Fin N → ℂ, ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = ∑ t, c t * eval (z y) (R t j) := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.pts
  choose! l analyticAtInProof l1 using s1
  obtain ⟨r, r1, I, ⟨J, j1Impl⟩, j2Impl⟩ := sumIdentity_56 (fun (y : Y) (μ : IntermediateFieldBaseSubmoduleSum κ d') => eval (z y) (finsuppAntidiagIffDegree μ)) (Δ * (d' + 1) ^ e) fun r J hJImpl =>
    h.deg d' r (fun i => finsuppAntidiagIffDegree (J i)) (fun i => isHomogeneousInProof_5 _) hJImpl
  choose w hw using j2Impl J j1Impl
  let R : (Fin m × Fin r → ℂ) → Fin m → MvPolynomial κ ℂ := fun x j => ∑ a, x (j, a) • finsuppAntidiagIffDegree (J a)
  have comapInProof_2 : ∀ x j, (R x j).IsHomogeneous d' := fun x j =>
    (homogeneousSubmodule κ ℂ d').sum_mem fun i _ => Submodule.smul_mem _ _ (isHomogeneousInProof_5 _)
  have re : ∀ x j p, eval p (R x j) = ∑ a, x (j, a) * eval p (finsuppAntidiagIffDegree (J a)) := fun x j p => by simp only [R, map_sum, smul_eval]
  have r2 : ∀ x i j, (R x i * E j - R x j * E i).IsHomogeneous (d' + d) := fun x i j =>
    ((comapInProof_2 x i).mul (hE j).1).sub ((comapInProof_2 x j).mul (hE i).1)
  let a : S × Fin m × Fin m → Fin m × Fin r → ℂ := fun p q =>
    (if q.1 = p.2.1 then eval (l p.1 • z p.1) (finsuppAntidiagIffDegree (J q.2)) * eval (l p.1 • z p.1) (E p.2.2) else 0) -
      if q.1 = p.2.2 then eval (l p.1 • z p.1) (finsuppAntidiagIffDegree (J q.2)) * eval (l p.1 • z p.1) (E p.2.1) else 0
  have a1 : ∀ p x, a p ⬝ᵥ x = l p.1 ^ (d' + d) * eval (z p.1) (R x p.2.1 * E p.2.2 - R x p.2.2 * E p.2.1) := fun p x => by
    rw [← mvPolynomialIdentity_11 (r2 x _ _), map_sub, map_mul, map_mul, re, re]
    simp only [a, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∀ (y : S) μ j (c : Prop) [Decidable c], PowLePowRightOneLeTwoCondition (β + Q * B)
      (if c then eval (l y • z y) (finsuppAntidiagIffDegree (d := d') μ) * eval (l y • z y) (E j) else 0) := fun y μ j c _ => by
    have k : ∀ i, PowLePowRightOneLeTwoCondition B ((l y • z y) i) := fun i => by simpa using l1 y y.2 i
    split_ifs
    · refine AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.mul ((submoduleInProof_357 μ).2 B _ k) ((hE j).2 B _ k)) ?_
      have : ((d' + d : ℕ) : ℝ) * B ≤ Q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) constantZeroImpl
      push_cast at this
      linarith
    · exact AevalIdentityDenseConditionCondition.P.aevalIff
  have c1 : Fintype.card (Fin m × Fin r) ≤ ρ := by
    simpa using (Nat.mul_le_mul m.le_succ r1).trans hρ
  have fr : ∀ V : Submodule ℂ (Fin m × Fin r → ℂ), Module.finrank ℂ V ≤ ρ := fun V =>
    (Submodule.finrank_le _).trans ((Module.finrank_fintype_fun_eq_card ℂ).le.trans c1)
  have sp := AevalIdentityDenseConditionCondition.P.hzkImpl _ _ a _ ρ (by positivity) (fun p q => subEqAddNegCard (a2 _ _ _ _) (a2 _ _ _ _)) (fr _)
  obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, PowLePowRightOneLeTwoCondition (ρ * (2 + (β + Q * B) + ρ)) (v j)}
  refine ⟨_, fr _, fun t => R (v t), fun t j => submoduleInProof_427 (fun _ => submoduleInProof_357 _) (fun _ => (v1 t).2 _) (le_trans ?_ (ex _)),
    fun t i j => s2 _ hQ _ (r2 _ i j) fun y hy => ?_, fun R' h1 h2 => ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.cast_le.2 (r1.trans ((Nat.le_mul_of_pos_left _ m.succ_pos).trans hρ))
  · exact (mul_eq_zero.1 ((a1 (⟨y, hy⟩, i, j) _).symm.trans ((v1 t).1 _))).resolve_left (pow_ne_zero _ (analyticAtInProof y hy))
  · choose u hu using fun j => fIdentity_19 (h1 j)
    let x : Fin m × Fin r → ℂ := fun q => ∑ μ, u q.1 μ * w μ q.2
    have x1 : ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = eval (z y) (R x j) := fun j y hy => by
      rw [← hu, evalIdentity_85, re]
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      beta_reduce
      rw [hw μ ⟨y, hy⟩, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v2.ge (sp x fun p => by
      have := h2 p.2.1 p.2.2 _ (sY p.1.2)
      rw [a1]
      simp only [map_sub, map_mul, x1 _ _ (sY p.1.2)] at this ⊢
      rw [this, mul_zero]))
    refine ⟨c, fun j y hy => ?_⟩
    rw [x1 j y hy, ← hc]
    simp only [re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end PureShimura.InvariantKernel.FiniteDimensionalCardInjAckData.H
