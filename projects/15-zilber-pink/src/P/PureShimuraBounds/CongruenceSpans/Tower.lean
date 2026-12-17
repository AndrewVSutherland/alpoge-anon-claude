import P.IntegralShimuraModels.AutomorphicGradedModel.DvdThreePos

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition)
variable {T : subgroupInProof} {D D' : Dt} {o : SubgroupMatRangeMatData T D} {α : PrimrecConstCondition D'.n D.n ℚ} {C : D'.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {x : T.X} {g g' : T.G} {γ γ' : memPts D'.n}

theorem matEqMul_2 (h : α * o.mat g = isAlgebraicIff γ.1 * α) (h' : α * o.mat g' = isAlgebraicIff γ'.1 * α) : α * o.mat (g * g') = isAlgebraicIff (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, mulIdentity_7, Matrix.mul_assoc]
theorem subalgebraIffAlgebraicIndependent : α * o.mat 1 = isAlgebraicIff (1 : memPts D'.n).1 * α := by rw [map_one, Matrix.mul_one, show isAlgebraicIff _ = 1 from idealIdentityEqOne, Matrix.one_mul]
theorem matEqMul_3 (h : α * o.mat g = isAlgebraicIff γ.1 * α) : α * o.mat g⁻¹ = isAlgebraicIff γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (idealIdentityIdentity γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem matEqPow (h : α * o.mat g = isAlgebraicIff γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = isAlgebraicIff (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using subalgebraIffAlgebraicIndependent
  | succ e a => simpa only [pow_succ] using matEqMul_2 a h
theorem depIdentityEq (t : ℂˣ) (x : T.X) : mvPolynomialEqAeval o α (t • x) = mvPolynomialEqAeval o α x := congrArg (algebraicIndependentEqZero α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem eqvMulIdentityEq {E : Dt} {β : PrimrecConstCondition E.n D.n ℚ} {δ : PrimrecConstCondition E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : mvPolynomialEqAeval o β (g • x) = algebraicIndependentEqZero δ (mvPolynomialEqAeval o α x) := by
  rw [mvPolynomialEqAeval, mvPolynomialEqAeval, o.eqv, ← mulIdentity_6, ← mulIdentity_6, h]
theorem mulIdentity_171 (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.algebraicNumbersIdentity g (m.z i) x, m.fMembership_2 i g a]
theorem unfoldEqInProof {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.valueNeZero_12 x; Units.ext ((mul_eq_right₀ n).1 ((renameEqAeval t x i).symm.trans (h i)))
theorem existsRationalPointAlgebraicNumbers {V : ValuationSubring ℂ} (r : m.RationalPointInProof AlgebraicNumbersImpl x) {t : ℂˣ} (h : m.Pt V (t • x)) : ∃ s : ℂˣ, m.Pt V (s • x) ∧ m.RationalPointInProof AlgebraicNumbersImpl (s • x) := by
  obtain ⟨c, k, u⟩ := (supportIff.1 h).2
  obtain ⟨i, q⟩ := valueEqZero_7 k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.mvPolynomialIdentity (by simp [e]), fun j => ?_⟩
  simpa [renameEqAeval, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem existsNeIffValuationBound {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, valuationBound⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using valuationBound i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (valuationBound l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def ackMembership (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def evalGtIdentity (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (ackMembership e l j)) * m.z (ackMembership e j j) ^ (r - A.card)
theorem matrixInProof_554 (A : Finset (Fin r)) (j : Fin r) : T.matrixInProof_16 r (evalGtIdentity e A j) := fun s x => by
  simp only [evalGtIdentity, map_mul, map_prod, map_pow, renameEqAeval, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem ackMembershipIdentity_4 (i) : T.ev x (m.z i) = T.ev x (m.z (ackMembership e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, ackMembership, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem ackMembershipNeZero : T.ev x (m.z (ackMembership e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.valueNeZero_12 x; k (by rw [ackMembershipIdentity_4 h n, z, zero_mul])
theorem ackMembershipEqExp (l l') : T.ev x (m.z (ackMembership e l l')) = T.ev x (m.z (ackMembership e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [ackMembershipIdentity_4 h n]
  simp only [ackMembership, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem finsuppIdentity_13 (A : Finset (Fin r)) (l) : T.ev x (evalGtIdentity e A l) =
    T.ev x (m.z (ackMembership e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [evalGtIdentity, map_mul, map_prod, map_pow, ackMembershipEqExp h n l, Finset.prod_congr rfl fun k _ => ackMembershipEqExp h n k l]
  generalize T.ev x (m.z (ackMembership e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem mulLeDim {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (ackMembership e j j)))) ∧
      ∀ A l, N (T.ev x (evalGtIdentity e A l)) ≤ N (T.ev x (m.z (ackMembership e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [ackMembershipIdentity_4 h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [finsuppIdentity_13 h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem valuationIff_53 (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (mulLeDim h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [ackMembershipIdentity_4 h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (ackMembershipNeZero h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem mulIdentityAevalIdentity : AlgRationalPointCondition := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, b1Impl, b2Impl⟩ := mulIdentity_101 h
  obtain ⟨a, e, v, cd, ch⟩ := is.aevalIdentity_18
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (mvPolynomialEqAeval o α x) (e i j) := v
  have mem : ∀ x, mvPolynomialEqAeval o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (depIdentityEq s x).symm⟩, fun p w => supportIff_5.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => eqvMulIdentityEq k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : mvPolynomialEqAeval o α x = y := (congrArg _ q).trans ((mulIdentity_6 α β y).symm.trans (by rw [b2Impl, adjoinIff]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (ackMembershipNeZero (v x) n))⁻¹ • x, depIdentityEq _ _, fun r i => ?_⟩
    rw [renameEqAeval, ackMembershipIdentity_4 (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (ackMembershipNeZero (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (ackMembership e l j)) (r (ackMembership e l' j)))
    rwa [ackMembershipEqExp (v x) n l, ackMembershipEqExp (v x) n l', mul_div_mul_left _ _ (ackMembershipNeZero (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [mvPolynomialEqAeval, ← mulIdentity_6, b1Impl, adjoinIff] using congrArg (algebraicIndependentEqZero β) q
  · obtain ⟨j, n, u⟩ := existsNeIffValuationBound w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (valuationIff_53 (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (ackMembership e l j) 1 + .single (ackMembership e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨ackMembership e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [ackMembership]⟩⟩, fun i s =>
        (valuationIff_53 (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (mvPolynomialEqAeval o α x) l / C.θ 3 (mvPolynomialEqAeval o α x) j) = 1 ∧ i = ackMembership e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [ackMembership, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (mulApplyOfRealAdd (mulApplyOfRealAdd h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, b2Impl, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.subMembership N, α * o.mat g = isAlgebraicIff γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, matEqMul_2 b d⟩⟩,
      1, one_mem _, subalgebraIffAlgebraicIndependent⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, matEqMul_3 b⟩⟩
    obtain ⟨M, m1, -, prodEqMul⟩ := (specIdentity_2 D D' α (subsemiringDep_5 h)).2 N p
    have l : m.subringInProof A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (prodEqMul γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.subMembership g).2 ⟨γ, subMembershipLePow t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.subMembership g).1 g.2
        ⟨_, subMembershipMembership_2 (mul_mem (mul_mem c (subMembershipLePow t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using expSym_16 δ.mul_inv (zModEqOne a)), matEqMul_2 (matEqMul_2 f b) (matEqMul_3 f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al natDegreeBound => ?_⟩
    obtain ⟨G, _, _, -, κ, injectiveIdentity, k1Impl, cd, -⟩ := l.valuationIdentity_6 ⊤
    haveI := Fact.mk hq
    obtain ⟨s, hMap_291⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ natDegreeBound)
    obtain ⟨g, rfl⟩ := injectiveIdentity s
    obtain ⟨γ, c, f⟩ := (is.subMembership g).1 g.2
    obtain ⟨n, n1, n2Impl⟩ := valuationIdentity hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ expSym_3)
    exact n1 (hMap_291 ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((k1Impl _).2 ⟨_, subMembershipMembership_2 (pow_mem c n) n2Impl, matEqPow f n⟩)))

theorem matrixStarIdentity : ExistsSingleSubringCondition := by
  intro T D D' o α C m h is
  obtain ⟨b1Impl, b2Impl, -⟩ := mulIdentityAevalIdentity T D D' o α C m h is
  obtain ⟨ζ, matrixInProof_62, mk⟩ := is.dimEqDim
  refine ⟨ζ, matrixInProof_62, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, starIdentity_2, subringInProof_8, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have zzImpl : ∀ {x x'}, T.SubgroupEquivSubmoduleCondition σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.fMembership_2 i g (l.le a), subringInProof_8]
  have key : ∀ x x' v, C.SrcTgtCoreConditionToRData σ (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') v → expSym (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.SubgroupEquivSubmoduleCondition σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (expSym_2 b (isSymmInProof c))
    simpa [unfoldEqInProof fun i => (zzImpl q i).trans (e i).symm] using q
  refine ⟨Φ, starIdentity_2, subringInProof_8, fun f r g a => fIdentity_2 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := totImpMem matrixEqZero_4 (T := linExpSym C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (b2Impl x').1
  obtain ⟨x, rfl, -⟩ := b1Impl _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.subMembership _).1 (inv_mem a)
  have z1Impl : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [renameEqAeval, ← zzImpl q i]
  rw [← depIdentityEq (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (expSym_2 e c) z1Impl _ (m.valuationBound_12.1 (l.adjoinLeSubmodule ⊤ a (fMemTop_3 r))).1, smulInvSmulMulIdentityEq, smulInvSmulMulIdentityEq]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (expSym_16 γ.mul_inv (expSym_2 e c)) (fun i => by rw [mulIdentity_171 (inv_mem a), mulIdentity_171 (inv_mem a), z1Impl]) f r).symm
  rw [eqvMulIdentityEq w, eqvMulIdentityEq w, arithmeticActionMulIdentity, arithmeticActionMulIdentity]
  exact arithmeticActionGtMul ((matrixEqZero_4 _ (linExpSym C) _ _ _ _ n).2.2.1 γ t).2 t

theorem normNonneg_3 (m : T.AlgebraicNumbersMatrixIntermediate) {f : T.R} (d : T.matrixInProof_16 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.valueNeZero_12 x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.matrixInProof_16 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.z1Impl j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem hk1Impl (D : Dt) : ∃ d, DenEqvCondition D D d 1 := by simpa only [show isAlgebraicIff (1 : memPts D.n).1 = 1 from idealIdentityEqOne] using existsRatLogSubsemiringDep (one_mem (D.subMembership 3))
theorem towerImpl (detMatrix : MatrixMatrixCondition_3) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) : ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := detMatrix D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨hk1Impl D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem sumIdentity_340 {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : MatrixMvPolynomialCondition D.n ℝ} (h : SiegelModularVarieties.IdealIndRenameBindData (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.castSubsemiringDep D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.castSubsemiringDep, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem addBound_82 : SubmoduleCompletionExplicitCondition_3 := by
  intro dep fin detMatrix subtypeEqIdeal logHeightBound colIdentity D C
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix C
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := colIdentity T D D o 1 C m (hk1Impl D) is
  obtain ⟨a, e, v, -⟩ := is.aevalIdentity_18
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (mvPolynomialEqAeval o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => existsExistsImpMulIdentity ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => b3Impl _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => normNonneg_3 m (matrixInProof_130 (g := g t.1) (m.z1Impl t.2))
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ y0Impl)
  obtain ⟨A₀, a0, -⟩ := B.model.aevalIdentity_3 _ y0Impl
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => logHeightBound T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (evalGtIdentity e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using totalDegreeLeC (matrixInProof_554 e t.1 t.2) (diagonalIdentity (m.z1Impl (ackMembership e t.2 t.2)) (C.r 3)))
    (fun i => diagonalIdentity (matrixInProof_130 (matrixInProof_554 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (b2Impl x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := existsNeIffValuationBound nnnormHom (B.model.ne _ (b2Impl x).1)
      obtain ⟨j', n', u'⟩ := existsNeIffValuationBound nnnormHom (B.model.ne _ (b2Impl (g i • x)).1)
      obtain ⟨A, k', valuationBound⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) l / C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [sumIdentity_340 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (sumIdentity_340 _ ((B.sep _ (b2Impl (g i • x)).1 _ (k.1.2.2.2 _ (b2Impl x).1)).2
        ⟨δ, dl, (mulIdentity_6 _ _ _).trans (by rw [b4Impl _ _ x (hg i)]; exact arithmeticActionMulIdentity _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ valuationBound) 2))
      have l2Impl := (c2 (i, ackMembership e j j) (g i • x) _ (mulLeDim (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have expLeNorm : ‖T.ev x (evalGtIdentity e t.1 t.2)‖ ≤ ‖T.ev x (m.z (ackMembership e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (mvPolynomialEqAeval o 1 x) k / C.θ 3 (mvPolynomialEqAeval o 1 x) j‖ := by
        exact_mod_cast (mulLeDim (v x) n nnnormHom u).2 t.1 t.2
      have logLeMul : ‖_‖ ≤ ‖T.ev x (m.z (ackMembership e j j))‖ := (mulLeDim (v x) n nnnormHom u).1 (ackMembership e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.algebraicNumbersIdentity] at l2Impl
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, smulInvSmulMulIdentityEq, inv_inv, finsuppIdentity_13 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (expLeNorm.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l2Impl _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (logLeMul.trans l2Impl) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, impOnePos (maxGt_3 (haveIOfFiniteGt key) (haveIOfFiniteGt fun i => (subtypeEqIdeal T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, z1Impl⟩ : ∃ x, mvPolynomialEqAeval o 1 x = y ∧ T.ev x (m.z (ackMembership e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := b1Impl y hy
    exact ⟨(Units.mk0 _ (ackMembershipNeZero (v x) n))⁻¹ • x, depIdentityEq _ _, by simp [renameEqAeval, ackMembershipNeZero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := existsNeIffValuationBound V.valuation.toMonoidWithZeroHom (B.model.ne _ (b2Impl (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) l / C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) j', impInProof_7 (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← b4Impl _ _ x (hg i), ← (b2Impl _).2.2.2, ← (b2Impl _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.mvPolynomialNeAeval _ _ _ ▸ t)⟩⟩
  have toSubmoduleInProof := (V.valuation_le_one_iff _).2 (vMembership_2 (fun i => by rw [ackMembershipIdentity_4 (v x) n, z1Impl, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (ackMembership e j' j')))).1 (by rw [fIdentity_3]; exact m.topBound bot_le (m.lamMembership V _))))
  rw [smulInvSmulMulIdentityEq, inv_inv] at toSubmoduleInProof
  rw [map_mul, map_pow, finsuppIdentity_13 (v x) n, z1Impl, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, smulInvSmulMulIdentityEq, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((mulLeDim (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' toSubmoduleInProof _))) 2)

end PureShimura.MBImpl
