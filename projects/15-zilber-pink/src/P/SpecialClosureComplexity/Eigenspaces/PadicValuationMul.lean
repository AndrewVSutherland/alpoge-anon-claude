import P.SpecialClosureComplexity.Eigenspaces.ArithmeticAction2
import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.dualNumber
open Matrix Set PureShimura.ChevalleyGroups.Jm
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : submoduleInProof_29 n K} {g g' ω ω' ε : FlipCondition n K} {h s : MatrixMvPolynomialCondition n K} {c d : Fin n → ℤ}
variable (A ε) in
def submoduleInProof_31 : Set (FlipCondition n K) := {x | x ∈ submoduleInProof_69 A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev mvPowerSeries_6 : FlipCondition n K := adjoinEqTop K fun a => d a ≠ 0
theorem univIdentity_18 (t : K) (g : FlipCondition n K) : pderivEqTotalDegree (mvPowerSeries_6 K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * pderivEqTotalDegree (mvPowerSeries_6 K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, mulEqAdd_13 mulIdentity_416 (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, mulIdentity_416])), one_mul, pderivEqTotalDegree,
    mul_smul_comm, mul_one, smul_mul_assoc, mulIdentity_416, show t • mvPowerSeries_6 K d + (1 - mvPowerSeries_6 K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [adjoinEqTop, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def matrixInProof_24 {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | rankLeMinpoly t c ∈ submoduleInProof_69 A}
  zero_mem' := show rankLeMinpoly t 0 ∈ submoduleInProof_69 A from oneIdentity_151 (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show rankLeMinpoly t (a + b) ∈ submoduleInProof_69 A from addEqPrimes t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := mulEqOne_46 p
    rwa [← left_inv_eq_right_inv (by rw [addEqPrimes t0, neg_add_cancel, oneIdentity_151] : rankLeMinpoly t (-a) * rankLeMinpoly t a = 1) r] at q
variable (σ : submoduleAddSubmonoid A ε h d)
include σ
theorem submoduleAddSubmonoid.eq : ε * mvPowerSeries_6 K d = mvPowerSeries_6 K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, mvPowerSeries_6, adjoinEqTop, diagonalEqSingle]
  split_ifs with f
  · rw [one_smul, σ.inlEqOne (singleMemSubmodule_8 b) f]
  · rw [zero_smul, mulVec_zero]
theorem submoduleAddSubmonoid.canonicalHeights_3 (w : ω ∈ subringMvPolynomial_2 A) : mvPowerSeries_6 K d * ω = mvPowerSeries_6 K d * ω * mvPowerSeries_6 K d :=
  mulIdentity_501 fun a b p q => σ.tosubmoduleInProof_19.subringMembership_38 w σ.ddImpl.1 a b (by rwa [not_not.1 q, sub_zero])
theorem submoduleAddSubmonoid.matrixInProof_4 (w : ω ∈ subringMvPolynomial_2 A) : ω * mvPowerSeries_6 K d = mvPowerSeries_6 K d * ω * mvPowerSeries_6 K d :=
  mulIdentity_718 fun a b p q => σ.tosubmoduleInProof_19.subringMembership_38 w σ.ddImpl.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem submoduleAddSubmonoid.aevalEquivEqMinpoly (k : g ∈ submoduleInProof_69 A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ submoduleInProof_31 A ε := by
  have e1 : (1 - ε) * (1 - mvPowerSeries_6 K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - mvPowerSeries_6 K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.canonicalHeights_3 σ.cenImpl, ← σ.matrixInProof_4 σ.cenImpl, σ.eq, mul_one, sub_self, sub_zero]
  have e3Impl : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have e4 : (1 - mvPowerSeries_6 K d) * (g - 1) * (1 - mvPowerSeries_6 K d) = 0 := Matrix.ext fun a b => by
    rw [mvPowerSeries_6, adjoinEqTop, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← e3Impl, mul_assoc, ((commuteInProof_29 k (sub_mem (one_mem _) σ.cenImpl)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - mvPowerSeries_6 K d) * ((g - 1) * ((1 - mvPowerSeries_6 K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - mvPowerSeries_6 K d) * (g - 1) * (1 - mvPowerSeries_6 K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [e4, mul_zero, zero_mul]
theorem submoduleAddSubmonoid.valueNeZero_382 (w : ω ∈ subringMvPolynomial_2 A) (z : ω * mvPowerSeries_6 K d ≠ 0) : pderivEqTotalDegree (mvPowerSeries_6 K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (mvPowerSeries_6 K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, mulIdentity_416, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.matrixInProof_4 w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.detIdentity_2 ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem submoduleAddSubmonoid.formallySmoothInProof_3 (a : MvPolynomialIsHomogeneousCondition A g) (f : ∀ s, subgroupInProof_8 A h s → g *ᵥ s = s) (p : c ∈ matrixInProof_16 A d) : g ∈ subringInProof_5 K c {0} := by
  obtain ⟨s, k, e⟩ := σ.valuationLtIsAlgebraic p
  exact gMemSubring_2 (by rw [← e, a, f s k])
theorem submoduleAddSubmonoid.submoduleMemSubring (ex : InvariantKernel.CharZeroIsNilpotentCondition) (a1 : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) (a2 : ∀ ω ∈ subringMvPolynomial_2 A, Commute ω g) (f : ∀ s, subgroupInProof_8 A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → FlipCondition n K, (∀ a, ω a ∈ subringMvPolynomial_2 A ∧ pderivEqTotalDegree (mvPowerSeries_6 K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → pderivEqTotalDegree (mvPowerSeries_6 K d) (ω a) = pderivEqTotalDegree (mvPowerSeries_6 K d) (ω i) * pderivEqTotalDegree (mvPowerSeries_6 K d) (ω b) := by
  have l := σ.tosubmoduleInProof_19
  have comapIffValuation : ∀ ω ∈ subringMvPolynomial_2 A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have eeImpl : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ subringMvPolynomial_2 A, pderivEqTotalDegree (mvPowerSeries_6 K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ submoduleInProof_3 A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [oneIdentity_90 mulIdentity_416]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [comapIffValuation ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.oneLtLog _ (eeImpl y) (by rw [castHomEqPolynomial σ.cenImpl, σ.aevalIff.2 (z ▸ addLeN.1 p d σ.ddImpl), mulVec_zero]))
    have r := (σ.pNeNatDegree ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (submoduleMembership_108 (fun c => σ.formallySmoothInProof_3 a1 f) (singleMemSubmodule_8 a))
    refine ⟨ω, w, σ.valueNeZero_382 w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, adjoinEqTop, diagonalEqSingle, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.inlEqOne p z, v, comapIffValuation φ u, q, l.mulIdentity_40 u w]
  choose ω w1Impl w2Impl submoduleExpSym submoduleInProof_20 using this
  refine ⟨ω, fun a => ⟨w1Impl a, w2Impl a, submoduleExpSym a, submoduleInProof_20 a _ (singleMemSubmodule_8 a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [submoduleExpSym i k.1, submoduleExpSym b k.2, submoduleExpSym a (by rw [σ.ddImpl.1 i a b z, k.1, k.2, add_zero]), oneIdentity_90 mulIdentity_416, one_mul]
  have y1Impl : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ submoduleInProof_3 A d (· a) := submoduleMembership_16 (singleMemSubmodule_8 i) (singleMemSubmodule_8 b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.polynomialEqCastHom σ.cenImpl, σ.inlEqOne (singleMemSubmodule_8 i) k]) fun k => by rw [← castHomEqPolynomial σ.cenImpl, σ.inlEqOne (singleMemSubmodule_8 b) k]
  have hRLeY : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.polynomialEqCastHom σ.cenImpl, ← mulVec_mulVec, castHomEqPolynomial σ.cenImpl, y2, y2]
  have maxInProof := a1.colIdentity (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [submoduleInProof_20 i _ (singleMemSubmodule_8 i), submoduleInProof_20 b _ (singleMemSubmodule_8 b), l.polynomialEqCastHom (w1Impl i), ← mulVec_mulVec, castHomEqPolynomial (w1Impl b), hRLeY, ← y2, submoduleInProof_20 a _ y1Impl, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at maxInProof
  have := σ.detIdentity_2 _ (sub_mem (w1Impl a) (mul_mem (w1Impl i) (w1Impl b))) _ y2 (fun y => z (by simpa using congrFun y a)) maxInProof
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, pderivEqTotalDegree (mvPowerSeries_6 K d) (ω * ε) = pderivEqTotalDegree (mvPowerSeries_6 K d) ω := fun ω => by rw [pderivEqTotalDegree, mul_assoc, mul_assoc, σ.eq, pderivEqTotalDegree, mul_assoc]
  rw [← q, this, q, mulEqAdd_13 mulIdentity_416 (Or.inl (σ.canonicalHeights_3 (w1Impl i)))]
theorem submoduleAddSubmonoid.cardLeFactorial (a : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : subgroupInProof_8 A h s)
    (q : A s = totalDegreeEqElim K c) : A (g *ᵥ s) = totalDegreeEqElim K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.singleEqDiagonal _ ⟨eqTopIffOneMulVec e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.colIdentity, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.colIdentity, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := existsNeZeroInjective r s (f s)
  rw [totalDegreeEqElim, totalDegreeEqElim, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem normNonnegMulApply {K : Type} [NormedField K] {a b : FlipCondition n K} {c c' : ℝ} (p : MvPolynomialCardCondition_2 c a) (q : MvPolynomialCardCondition_2 c' b) : MvPolynomialCardCondition_2 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : submoduleInProof_29 n ℚ_[p]} {ε : FlipCondition n ℚ_[p]} {h : MatrixMvPolynomialCondition n ℚ_[p]} {d : Fin n → ℤ} (σ : submoduleAddSubmonoid A ε h d) (ex : InvariantKernel.CharZeroIsNilpotentCondition)
include σ ex
theorem submoduleAddSubmonoid.tor {ι : Type} {m m' : ι → FlipCondition n ℚ_[p]} (a : ∀ i, MvPolynomialIsHomogeneousCondition A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ subringMvPolynomial_2 A, Commute ω (m i)) ∧
    ∀ s, subgroupInProof_8 A h s → m i *ᵥ s = s) (b : MeasurableCondition_2 fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, rankLeMinpoly (p : ℚ_[p]) (c i) ∈ submoduleInProof_31 A ε) ∧ MeasurableCondition_2 fun i => rankLeMinpoly (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ matrixInProof_16 A d, η ∈ matrixInProof_24 A p0 ∧ ∀ c ∈ matrixInProof_16 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (σ.pNeNatDegree ex p0 z).2
      exact ⟨η, q1Impl, q3Impl, fun c q => ⟨q4Impl c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := inlBound _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω w1Impl w2Impl using fun i => σ.submoduleMemSubring ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (pderivEqTotalDegree (mvPowerSeries_6 _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [w2Impl i s a b z, Padic.valuation_mul (w1Impl i s).2.1 (w1Impl i b).2.1], fun a z => by
      simp only [(w1Impl i a).2.2.1 z, oneIdentity_90 mulIdentity_416, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ matrixInProof_16 A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ matrixInProof_24 A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.aevalEquivEqMinpoly (c2 i) fun s t y _ => by simp [rankLeMinpoly, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (rankLeMinpoly (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [rankLeMinpoly, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.formallySmoothInProof_3 (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (w1Impl i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (leRflHaveIMem (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(w1Impl i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.cenImpl).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have inlInr_2 := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, pderivEqTotalDegree (mvPowerSeries_6 ℚ_[p] d) (ω * mvPowerSeries_6 _ d) = pderivEqTotalDegree (mvPowerSeries_6 _ d) ω := fun ω => by rw [pderivEqTotalDegree, mul_assoc, mul_assoc, mulIdentity_416, pderivEqTotalDegree, mul_assoc]
  convert existsValuationSubringAlgebraMap ((subringMvPolynomial_2 A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (mvPowerSeries_6 _ d))) (δ := pderivEqTotalDegree (mvPowerSeries_6 _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) inlInr_2 univIdentity_18
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.valueNeZero_382 x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * mvPowerSeries_6 _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (w1Impl i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.inlEqOne (singleMemSubmodule_8 t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, mvPowerSeries_6, adjoinEqTop, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i inlInr_2 t
  show ‖pderivEqTotalDegree _ _‖ ≤ _
  rw [univIdentity_18, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (w1Impl i t).2.1), Padic.valuation_mul y (w1Impl i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem submoduleAddSubmonoid.sMemEval (fx : SubmoduleFinrankCondition_3) (G : Subgroup (FlipCondition n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, MvPolynomialIsHomogeneousCondition A g.1 ∧ ∀ ω ∈ subringMvPolynomial_2 A, Commute ω g.1)
    (g2 : ∀ g : (FlipCondition n ℚ_[p])ˣ, g.1 ∈ submoduleInProof_31 A ε → g ∈ G) (continuousLinearMapInProof : MeasurableCondition_2 fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, MvPolynomialCardCondition_2 R g.1) → ∃ x ∈ submoduleInProof_31 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, MvPolynomialCardCondition_2 C (x * g.1 * x') := by
  have l := σ.tosubmoduleInProof_19
  have un : ∀ x ∈ submoduleInProof_31 A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := mulEqOne_46 a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.factorialBound σ.grImpl G (fun g a => (g1 g a).1) fun j z s => by
    have k := (isNilpotentSingle σ.ddImpl.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨expMemSubmodule_3 (isNilpotentSingle σ.ddImpl.1 z) s, by
      obtain ⟨c, e, -⟩ := cardGtSum k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.polynomialEqCastHom σ.cenImpl, σ.inlEqOne (singleMemSubmodule_8 j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.aevalEquivEqMinpoly (Submonoid.subset_closure (l.valuationBound_8 (c g).hu.1 (isNilpotentInProof_13 (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.aevalEquivEqMinpoly (Submonoid.subset_closure (l.valuationBound_8 (c g).hvImpl.1 (isNilpotentInProof_13 (c g).hvImpl.2.1))) fun a b y z =>
    (c g).hvImpl.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, MvPolynomialIsHomogeneousCondition A g.1.1 := fun g => (g1 _ g.2).1
  have lieLeNorm : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have matrixIdentity_5 : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have baseSuppIdentity : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [matrixIdentity_5, matrixIdentity_5, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (lieLeNorm _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).hvImpl.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.grImpl]; ext a b
      rw [totalDegreeEqElim, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, subgroupInProof_8 A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.singleEqDiagonal s k
        rw [matrixIdentity_5, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.cardLeFactorial (hm w) (lieLeNorm w) a b k q, σ.cardLeFactorial (hm r) (lieLeNorm r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (lieLeNorm r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := existsNeZeroInjective (lieLeNorm w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at baseSuppIdentity
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, lieLeNorm _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (baseSuppIdentity g) (hf _)⟩) fun a b => let ⟨C, e⟩ := continuousLinearMapInProof a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, MeasurableCondition_2 (fun g => (F g).1.1) → MeasurableCondition_2 fun g => (F g)⁻¹.1.1 := fun b => l.measurableCondition_39 (fun _ => hm _) (fun _ => lieLeNorm _) b
  obtain ⟨a, b, boundedDegreePolynomial, bbImpl, e⟩ : ∃ a b : G → G, MeasurableCondition_2 (fun g => (a g).1.1) ∧ MeasurableCondition_2 (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), MeasurableCondition_2.mul (MeasurableCondition_2.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← addEqPrimes p0, left_inv_eq_right_inv (by rw [hT, addEqPrimes p0, neg_add_cancel, oneIdentity_151] : rankLeMinpoly _ (-t g) * (T g).1.1 = 1) (lieLeNorm _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, q1Impl⟩ := measurableConditionIffNorm.1 boundedDegreePolynomial
  obtain ⟨C2Impl, q2Impl⟩ := measurableConditionIffNorm.1 (bi boundedDegreePolynomial)
  obtain ⟨fEqFinrank, q3Impl⟩ := measurableConditionIffNorm.1 bbImpl
  obtain ⟨logHeightDistinct, q4Impl⟩ := measurableConditionIffNorm.1 (bi bbImpl)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 C2Impl) (max fEqFinrank logHeightDistinct)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (q1Impl _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (q2Impl _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (q3Impl _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (q4Impl _ i j))⟩
  refine ⟨n * (n * (n * (logHeightDistinct * C2Impl) * C) * (n * (C1 * fEqFinrank))), fun Δ k R => ?_⟩
  obtain ⟨z, z1Impl, z2Impl⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, z1Impl⟩⁻¹, rfl⟩
  obtain ⟨x, x1, x2Impl⟩ := (hm (b y)⁻¹).evalGtIdentity (lieLeNorm _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [matrixIdentity_5, matrixIdentity_5, matrixIdentity_5, hT, x2Impl, mul_assoc, mul_eq_one_comm.1 (lieLeNorm _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, lieLeNorm ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.cenImpl)).eq
    rw [matrixIdentity_5, matrixIdentity_5, matrixIdentity_5, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (lieLeNorm _), one_mul]
  · convert normNonnegMulApply (normNonnegMulApply (normNonnegMulApply (q4Impl y) (q2Impl y)) (z2Impl g q)) (normNonnegMulApply (q1Impl y) (q3Impl y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end PureShimura.SpecialClosureComplexity.dualNumber
