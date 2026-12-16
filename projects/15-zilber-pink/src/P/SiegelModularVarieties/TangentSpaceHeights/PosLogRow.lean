import P.SiegelModularVarieties.TangentSpaceHeights.GermPosLog
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

section loc
variable {k : Type} [Field k] (v : AbsoluteValue k ℝ) {E : ℝ}
def submoduleInProof_103 (E : ℝ) : Prop := 1 ≤ E ∧ ∀ p q, v (p + q) ≤ E * max (v p) (v q)
variable {ν C : Type} [Fintype C] {ρ : ℕ} (row : ν → Fin ρ → k) (wt : ν → ℝ) (Q : Set ν)
def submoduleAddSubmonoid (C : Type) [Fintype C] (b : ℝ) (r : Fin ρ → k) : Prop :=
  ∃ (A : C → k) (ι : C → ν), r = ∑ c, A c • row (ι c) ∧ ∀ c, ι c ∈ Q ∧ v (A c) * wt (ι c) ≤ b
def IntermediateFieldBaseSubmoduleSum (R : ℝ) : Prop := ∀ I : Fin ρ → ν, (∀ j, I j ∈ Q) → v (Matrix.of fun j => row (I j)).det ≤ R * ∏ j, wt (I j)
variable {v row wt Q}
theorem submoduleInProof_103.add (h : submoduleInProof_103 v E) {p q : k} {b : ℝ} (hp : v p ≤ b) (hq : v q ≤ b) : v (p + q) ≤ E * b :=
  (h.2 p q).trans (mul_le_mul_of_nonneg_left (max_le hp hq) (zero_le_one.trans h.1))
theorem submoduleInProof_103.mprInProof (h : submoduleInProof_103 v E) {ι : Type} (t : Finset ι) (f : ι → k) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i ∈ t, v (f i) ≤ b) :
    v (∑ i ∈ t, f i) ≤ E ^ t.card * b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hb
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact h.add ((hf a (Finset.mem_insert_self _ _)).trans (le_mul_of_one_le_left hb (one_le_pow₀ h.1)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem submoduleAddSubmonoid.ackMembership (c₀ : C) {j : ν} (hj : j ∈ Q) {b : ℝ} (hb : wt j ≤ b) (h0 : 0 ≤ b) : submoduleAddSubmonoid v row wt Q C b (row j) := by
  classical
  refine ⟨Pi.single c₀ 1, fun _ => j, by rw [← Finset.sum_smul, Finset.sum_pi_single']; simp, fun c => ⟨hj, ?_⟩⟩
  by_cases e : c = c₀ <;> simp [e, hb, h0]
theorem matrixDet_18 (h : submoduleInProof_103 v E) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ j, 0 ≤ wt j) (hM : IntermediateFieldBaseSubmoduleSum v row wt Q R) {b : Fin ρ → ℝ}
    (hb : ∀ j, 0 ≤ b j) {r : Fin ρ → Fin ρ → k} (hr : ∀ j, submoduleAddSubmonoid v row wt Q C (b j) (r j)) :
    v (Matrix.of r).det ≤ E ^ Fintype.card (Fin ρ → C) * (R * ∏ j, b j) := by
  classical
  choose A ι e hA using hr
  have e1 : (Matrix.of r).det = ∑ J : Fin ρ → C, (∏ j, A j (J j)) * (Matrix.of fun j => row (ι j (J j))).det := by
    rw [funext e]
    refine ((Matrix.detRowAlternating (R := k) (n := Fin ρ)).toMultilinearMap.map_sum
      (fun j c => A j c • row (ι j c))).trans (Finset.sum_congr rfl fun J _ => ?_)
    exact MultilinearMap.map_smul_univ _ _ _
  rw [e1]
  refine h.mprInProof _ _ (mul_nonneg hR (Finset.prod_nonneg fun j _ => hb j)) fun J _ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul_of_nonneg_left (hM _ fun j => (hA j _).1) (Finset.prod_nonneg fun j _ => v.nonneg _)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hR
  gcongr with j
  · exact fun j _ => mul_nonneg (v.nonneg _) (hw _)
  · exact (hA j _).2
theorem maxIdentity_7 (p q : k) : ⨆ i, v (![p, q] i) = max (v p) (v q) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 1))
end loc

theorem algebraMapLePow_2 {ι : Type} (P : MvPolynomial ι ℚ) : ∃ (n : ℕ) (Q : Finset ℚ), ∀ (k : Type) [Field k] [Algebra ℚ k]
    (v : AbsoluteValue k ℝ) (E : ℝ) (x : ι → k), submoduleInProof_103 v E → (∀ i, v (x i) ≤ E) → (∀ q ∈ Q, v (algebraMap ℚ k q) ≤ E) →
      v (aeval x P) ≤ E ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨1, {a}, fun k _ _ v E x _ _ h => by rw [MvPolynomial.aeval_C, pow_one]; exact h a (by simp)⟩
  | add p q hp hq =>
    obtain ⟨n, Q, h⟩ := hp
    obtain ⟨n', Q', h'⟩ := hq
    refine ⟨n + n' + 1, Q ∪ Q', fun k _ _ v E x a b c => ?_⟩
    rw [map_add, pow_succ']
    exact a.add ((h k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
      ((h' k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
  | mul_X p i hp =>
    obtain ⟨n, Q, h⟩ := hp
    refine ⟨n + 1, Q, fun k _ _ v E x a b c => ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, pow_succ]
    exact mul_le_mul (h k v E x a b c) (b i) (v.nonneg _) (pow_nonneg (zero_le_one.trans a.1) _)

theorem mvPolynomialIdentity_26 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : ι → A)
    (P : MvPolynomial ι ℚ) : f (aeval x P) = aeval (fun i => f (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, RingHom.map_rat_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

instance (𝒰 : Ultrafilter ℕ) : CharZero (Germ (𝒰 : Filter ℕ) ℂ) :=
  charZero_of_injective_ringHom ((Germ.coeRingHom (𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective

variable (S : UltrafilterNumberFieldPosGermData)
abbrev dEqAdd := ∀ m, S.k m
def toFunInvFun_3 : dEqAdd S →+* S.G :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun m => (algebraMap (S.k m) ℂ).comp (Pi.evalRingHom _ m))
variable {S}
theorem filterIff_15 {x y : dEqAdd S} : toFunInvFun_3 S x = toFunInvFun_3 S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans (eventually_congr (.of_forall fun _ => Subtype.val_injective.eq_iff))
theorem divEqMulInvMapMulEq_2 (x : dEqAdd S) : toFunInvFun_3 S x⁻¹ = (toFunInvFun_3 S x)⁻¹ := rfl
theorem divEqMulInvMapMulEq (x y : dEqAdd S) : toFunInvFun_3 S (x / y) = toFunInvFun_3 S x / toFunInvFun_3 S y := by rw [div_eq_mul_inv, map_mul, divEqMulInvMapMulEq_2, div_eq_mul_inv]
theorem powIdentity_402 (x : dEqAdd S) (n : ℤ) : toFunInvFun_3 S (x ^ n) = toFunInvFun_3 S x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, divEqMulInvMapMulEq_2, map_pow]
theorem filterIff_11 {x : dEqAdd S} : toFunInvFun_3 S x ≠ 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 := by
  rw [Ne, ← map_zero (toFunInvFun_3 S), filterIff_15, Ultrafilter.eventually_not]
  rfl
theorem tendstoIff_4 {z : dEqAdd S} : toFunInvFun_3 S z ∈ S.o ↔ Tendsto (S.ht z) S.𝒰 (𝓝 0) :=
  ⟨fun ⟨x, e, h⟩ => h.congr' (((filterIff_15 (x := z) (y := x)).1 e).mono fun m hm => by simp only [UltrafilterNumberFieldPosGermData.ht, hm]),
    fun h => ⟨z, rfl, h⟩⟩
theorem heightIdentity_17 (h0 : submoduleField) (k : snocLast) [NumberField k] (p q : k) (hq : q ≠ 0) :
    sInfAlg (fun i => (![p, q] i : ℂ)) = Height.logHeight₁ (p / q) / Module.finrank ℚ k :=
  ((h0.1 (Fin 2) _).1 _ ⟨k, inferInstance, ![p, q], 1, one_ne_zero, fun e => hq (congrFun e 1), fun i => (one_mul _).symm,
    by rw [Height.logHeight₁_div_eq_logHeight, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1

def castHomEqIffEq {k ν : Type} [Field k] {ρ : ℕ} (logLeNatAbs : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (j : ν) (i : Fin ρ) : k :=
  (if logLeNatAbs j then ξ j else 1)⁻¹ * d i j
def maxAbsoluteValue {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (logLeNatAbs : ν → Bool) (ξ : ν → k) (j : ν) : ℝ :=
  if logLeNatAbs j then 1 else max 1 (v (ξ j)) ^ 2
theorem valuePos_27 {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (logLeNatAbs : ν → Bool) (ξ : ν → k) (j : ν) : 0 < maxAbsoluteValue v logLeNatAbs ξ j := by
  unfold maxAbsoluteValue
  split_ifs <;> positivity

theorem matrixNeLog_3 {k ν τ : Type} [Field k] [Fintype ν] [Fintype τ] {ρ a n : ℕ} (ha : 0 < a) (v : AbsoluteValue k ℝ)
    (logLeNatAbs : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (t : τ → k) {y y' : k} (hy : y' ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hvImpl : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) {Q : Set ν} (hQ : ∀ j ∈ Q, logLeNatAbs j = true → ξ j ≠ 0)
    (h : ∀ E R, submoduleInProof_103 v E → (∀ x, v (t x) ≤ E) → 0 ≤ R → IntermediateFieldBaseSubmoduleSum v (castHomEqIffEq logLeNatAbs ξ d) (maxAbsoluteValue v logLeNatAbs ξ) Q R →
      v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) :
    ∃ I : Fin ρ → ν, (∀ j, I j ∈ Q) ∧ (Matrix.of fun i j => d i (I j)).det ≠ 0 ∧
      Real.log (max (v y) (v y')) - n * ∑ x, posLog (v (t x)) ≤ a * (Real.log (v (Matrix.of fun i j => d i (I j)).det) -
        ∑ j, if logLeNatAbs (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) + n * s := by
  have p0 : ∀ x, 0 ≤ posLog (v (t x)) := fun _ => Real.posLog_nonneg
  have p1 : 0 ≤ ∑ x, posLog (v (t x)) := Finset.sum_nonneg fun x _ => p0 x
  have h' := fun R => h (Real.exp (s + ∑ x, posLog (v (t x)))) R ⟨Real.one_le_exp (by linarith), fun p q =>
    (hvImpl p q).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (le_max_of_le_left (v.nonneg _)))⟩
    fun x => (Real.le_exp_log _).trans (Real.exp_le_exp.2 (by
      have a1 := Finset.single_le_sum (fun x _ => p0 x) (Finset.mem_univ x)
      have a2 : Real.log (v (t x)) ≤ posLog (v (t x)) := le_max_right _ _
      linarith))
  have y0Impl := v.pos hy
  have finsuppStrictBound : ∀ I : Fin ρ → ν, 0 < ∏ j, maxAbsoluteValue v logLeNatAbs ξ (I j) := fun I => Finset.prod_pos fun j _ => valuePos_27 _ _ _ _
  obtain ⟨I, hI, hm⟩ := Set.exists_max_image {I : Fin ρ → ν | ∀ j, I j ∈ Q}
    (fun I => v (Matrix.of fun j => castHomEqIffEq logLeNatAbs ξ d (I j)).det / ∏ j, maxAbsoluteValue v logLeNatAbs ξ (I j)) (Set.toFinite _) (by
      by_contra hn
      have := (h' 0 le_rfl fun I hI => absurd ⟨I, hI⟩ hn).2
      rw [zero_pow ha.ne', mul_zero] at this
      linarith)
  have h1 := h' _ (div_nonneg (v.nonneg _) (finsuppStrictBound I).le) fun J hJImpl => (div_le_iff₀ (finsuppStrictBound J)).1 (hm J hJImpl)
  have e1 : (Matrix.of fun j => castHomEqIffEq logLeNatAbs ξ d (I j)).det =
      (∏ j, (if logLeNatAbs (I j) then ξ (I j) else 1)⁻¹) * (Matrix.of fun i j => d i (I j)).det := by
    rw [← Matrix.det_transpose]
    exact Matrix.det_mul_row _ (Matrix.of fun i j => d i (I j))
  rw [e1] at h1
  have d0 : (Matrix.of fun i j => d i (I j)).det ≠ 0 := fun e => by
    have := h1.2
    rw [e, mul_zero, map_zero, zero_div, zero_pow ha.ne', mul_zero] at this
    linarith
  have n0 : ∀ j, v (if logLeNatAbs (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := fun j => v.ne_zero (inv_ne_zero (by
    split_ifs with e
    · exact hQ _ (hI j) e
    · exact one_ne_zero))
  refine ⟨I, hI, d0, ?_⟩
  have n1 : ∏ j, v (if logLeNatAbs (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => n0 j
  have h2 := Real.log_le_log (lt_max_of_lt_right y0Impl) (max_le h1.1 h1.2)
  rw [map_mul, map_prod, Real.log_mul (by positivity) (pow_ne_zero _ (div_ne_zero (mul_ne_zero n1 (v.ne_zero d0)) (finsuppStrictBound I).ne')),
    Real.log_pow, Real.log_pow, Real.log_exp, Real.log_div (mul_ne_zero n1 (v.ne_zero d0)) (finsuppStrictBound I).ne',
    Real.log_mul n1 (v.ne_zero d0), Real.log_prod fun j _ => n0 j, Real.log_prod fun j _ => (valuePos_27 _ _ _ _).ne'] at h2
  have e2 : ∑ j, (if logLeNatAbs (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) =
      ∑ j, Real.log (maxAbsoluteValue v logLeNatAbs ξ (I j)) - ∑ j, Real.log (v (if logLeNatAbs (I j) then ξ (I j) else 1)⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold maxAbsoluteValue
    split_ifs <;> simp [Real.posLog_eq_log_max_one (v.nonneg _)]
  rw [e2]
  linarith

theorem elimEqSum_2 {τ : Type} [Fintype τ] (n : ℕ) (f : Option τ → ℝ) :
    ∑ b : Option τ, ((b.elim 1 fun _ => -(n : ℤ) : ℤ) : ℝ) * f b = f none - n * ∑ x, f (some x) := by
  simp [Fintype.sum_option, Finset.mul_sum, sub_eq_add_neg]
theorem mulDivAssocDivLtIffLt {a b c n ε h : ℝ} (hh : 0 < h) (h1 : a - n * b ≤ ε / 2 * h) (e : c = b / h) (h2 : n * c < ε / 2) :
    a / h < ε := by
  rw [e, ← mul_div_assoc, div_lt_iff₀ hh] at h2
  rw [div_lt_iff₀ hh]
  linarith

theorem keyElimMem (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) (k₀ : Subfield S.G) (hk : ↑k₀ = S.o) {ν τ : Type} [Fintype ν] [Fintype τ]
    {ρ : ℕ} (a n : ℕ) (ha : 0 < a) (ξ : ν → dEqAdd S) (δ : Fin ρ → Derivation k₀ S.G S.G) (d : Fin ρ → ν → dEqAdd S)
    (logLeNatAbs : ν → Bool) (supportLeLog : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ) (hO : ∀ j, toFunInvFun_3 S (ξ j) ∈ S.idealMvPowerSeries)
    (htrImpl : Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => toFunInvFun_3 S (ξ j))) = ρ)
    (hd : ∀ i j, δ i (toFunInvFun_3 S (ξ j)) = toFunInvFun_3 S (d i j)) (hW : ∀ m, @submoduleInProof_3 (S.k m) (S.existsNumberFieldFinrank m) (supportLeLog m) (w m))
    (hw : Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0)) (t : τ → dEqAdd S) (ht : ∀ x, toFunInvFun_3 S (t x) ∈ k₀) (y y' : dEqAdd S)
    (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ v : AbsoluteValue (S.k m) ℝ, ∃ Q : Set ν,
      (∀ j ∈ Q, logLeNatAbs j = true → ξ j m ≠ 0 ∧ ∀ O : ValuationSubring ℂ, (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) →
        ¬ supportLeLog m O → v (ξ j m) = 1) ∧ ∀ E R, submoduleInProof_103 v E → (∀ x, v (t x m) ≤ E) → 0 ≤ R →
        IntermediateFieldBaseSubmoduleSum v (castHomEqIffEq logLeNatAbs (ξ · m) fun i j => d i j m) (maxAbsoluteValue v logLeNatAbs (ξ · m)) Q R →
          v (y m) ≤ E ^ n * R ^ a ∧ v (y' m) ≤ E ^ n * R ^ a) : toFunInvFun_3 S y / toFunInvFun_3 S y' ∈ k₀ := by
  have key := tanInProof S k₀ ν (Option τ) (fun _ => Fin 2) ρ a n ξ δ d
    (fun m b => b.elim ![y m, y' m] fun x => ![t x m, 1]) (fun b => b.elim 1 fun _ => -n) supportLeLog w hk.le hO htrImpl hd hW hw
    (h.mono fun m hm => ⟨by
      rintro (_ | x) e
      · exact hm.1 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1), fun v s hs hvImpl => by
      obtain ⟨Q, q1Impl, q2Impl⟩ := hm.2 v
      obtain ⟨I, i1Impl, i2Impl, i3Impl⟩ := matrixNeLog_3 ha v logLeNatAbs (ξ · m) (fun i j => d i j m) (t · m) hm.1 hs hvImpl
        (fun j hj e => (q1Impl j hj e).1) q2Impl
      refine ⟨I, fun j => logLeNatAbs (I j), i2Impl, fun j => q1Impl _ (i1Impl j), le_trans (le_of_eq ?_) i3Impl⟩
      refine (elimEqSum_2 n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (maxIdentity_7 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (maxIdentity_7 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]⟩)
  rw [← divEqMulInvMapMulEq, ← SetLike.mem_coe, hk, tendstoIff_4]
  have t0 : Tendsto (fun m => n * ∑ x, S.ht (t x) m) S.𝒰 (𝓝 0) := by
    have := (tendsto_finset_sum Finset.univ fun x _ => tendstoIff_4.1 (hk.le (ht x))).const_mul (n : ℝ)
    rwa [Finset.sum_const_zero, mul_zero] at this
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun m => hb.trans_le ?_, fun ε hε => ?_⟩
  · have := S.existsNumberFieldFinrank m
    exact div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (S.pos m).le
  filter_upwards [key (ε / 2) (by linarith), (tendsto_order.1 t0).2 (ε / 2) (by linarith), h] with m a1 a2 a3
  have := S.existsNumberFieldFinrank m
  refine lt_of_eq_of_lt (congrArg (· / S.h m) (heightIdentity_17 h0 _ _ _ a3.1).symm)
    (mulDivAssocDivLtIffLt (S.pos m) ((elimEqSum_2 n _).ge.trans a1) ?_ a2)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => congrArg (· / S.h m) ((heightIdentity_17 h0 _ (t x m) 1 one_ne_zero).trans (by rw [div_one])).symm

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
