import P.InvariantKernelsAndNorms.WeightFiltrations.ReprMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {n : ℕ} {D : Dt} {x y v p : MatrixMvPolynomialCondition D.n ℝ} {T : ℝ}

theorem cardOnePoint_2 {α : Type} (S : ℕ → Finset α) (μ : ℕ → ℕ) (a₀ : α) {B : ℝ}
    (h : ∀ K, ∑ k ∈ Finset.range K, (S k).card * (μ k : ℝ)⁻¹ ≤ B) : ∃ (p : ℕ → α) (m : ℕ → ℕ),
      (∀ k, ∀ a ∈ S k, ∃ i, p i = a ∧ m i = μ k) ∧ (∀ i, p i = a₀ ∧ m i = 0 ∨ ∃ k, p i ∈ S k ∧ m i = μ k) ∧
        ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ B := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Σ k, S k)
  refine ⟨Function.extend e (·.2.1) fun _ => a₀, Function.extend e (μ ·.1) 0, fun k a m =>
    ⟨e ⟨k, a, m⟩, he.extend_apply _ _ _, he.extend_apply _ _ _⟩, fun i => ?_, fun s => ?_⟩
  · by_cases k : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := k
      exact .inr ⟨a.1, by rw [he.extend_apply]; exact a.2.2, he.extend_apply _ _ _⟩
    · exact .inl ⟨Function.extend_apply' _ _ _ k, Function.extend_apply' _ _ _ k⟩
  rw [← Finset.sum_preimage e s he.injOn _ fun i _ k => by rw [Function.extend_apply' _ _ _ k]; simp]
  simp only [he.extend_apply]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.range ((s.preimage e he.injOn).sup (·.1) + 1)).sigma
    fun _ => Finset.univ) (fun a m => Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := (·.1)) m)),
      Finset.mem_univ _⟩) fun _ _ _ => by positivity) (le_trans (le_of_eq ?_) (h ((s.preimage e he.injOn).sup (·.1) + 1)))
  rw [Finset.sum_sigma]
  simp

theorem powerSeriesEqTeichmuller (n : ℕ) : ∃ r : ℕ, ∀ K, ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 2 ^ r := by
  have s := ((summable_nat_add_iff 3).2 (Real.summable_pow_mul_exp_neg_nat_mul n one_pos)).mul_left (2 ^ n * Real.exp 3)
  refine (pow_unbounded_of_one_lt _ one_lt_two).imp fun r a K => le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((s.sum_le_tsum _ fun _ _ => by positivity).trans a.le)
  rw [mul_mul_mul_comm, ← mul_pow, ← Real.exp_add]
  push_cast
  gcongr <;> linarith

def MvPolynomialValuationCondition (v : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ y : MatrixMvPolynomialCondition D.n ℝ, ⁅v, ⁅v, ⁅v, y⁆⁆⁆ = 0
theorem MvPolynomialValuationCondition.smImpl (h : MvPolynomialValuationCondition v) (c : ℝ) : MvPolynomialValuationCondition (c • v) := fun y => by simp only [smul_lie, lie_smul, h y, smul_zero]
theorem existsElimAlgebraicIndependent (h : MvPolynomialValuationCondition v) (y : MatrixMvPolynomialCondition D.n ℝ) : inlInProof D v y = y + ⁅v, y⁆ + (2 : ℝ)⁻¹ • ⁅v, ⁅v, y⁆⁆ := by
  refine ((N.AddMonoidHomLeftExpContinuousTheory.hasSumGtFactorial_2 (ad D.L ℝ v) y).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k m => ?_)).trans ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt Finset.mem_range.2 m))
    rw [pow_add, pow_three, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y = 0 from h y, mulVec_zero,
      smul_zero]
  · show _ = y + ad D.L ℝ v *ᵥ y + (2 : ℝ)⁻¹ • ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y
    simp [Finset.sum_range_succ, pow_two]

theorem aevalIdentity (a : v ∈ laurentSeries D.n) (h : MvPolynomialValuationCondition v) : ∃ γ ∈ D.subMembership 3, ∀ y, arithmeticAction γ y = inlInProof D ((6 : ℝ) • v) y := by
  have k : ∀ v ∈ laurentSeries D.n, MvPolynomialValuationCondition v → ∃ A : FlipCondition D.n ℤ, expSym 3 A 1 ∧ ∀ y, A.map (Int.cast : ℤ → ℝ) *ᵥ y = inlInProof D ((6 : ℝ) • v) y := by
    rintro _ ⟨b, rfl⟩ h
    refine ⟨1 + 3 • (2 • ad D.L ℤ b + 6 • (ad D.L ℤ b * ad D.L ℤ b)), fun i j => by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact Dvd.intro _ rfl, fun y => ?_⟩
    rw [existsElimAlgebraicIndependent (h.smImpl 6)]
    show (Int.castRingHom ℝ).mapMatrix _ *ᵥ y = _
    simp only [map_add, map_nsmul, map_mul, map_one, ← N.endInProof.subringExtEqCastHom, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
      smul_lie, lie_smul]
    show y + 3 • (2 • ⁅mkCardIdentity _ b, y⁆ + 6 • ⁅mkCardIdentity _ b, ⁅mkCardIdentity _ b, y⁆⁆) = _
    module
  obtain ⟨A, c, e⟩ := k v a h
  obtain ⟨A', -, e'⟩ := k (-v) (neg_mem a) (by simpa using h.smImpl (-1))
  have i : A * A' = 1 := mulVec_injective (funext fun b => injectiveCardIdentity (by
    rw [← mulVec_mulVec, cardIdentityCast, cardIdentityCast, e, e', smul_neg, (denProdPos D).inv, one_mulVec]))
  have m := mem_connectedComponentIn D.mem
  refine ⟨⟨A, A', i, mul_eq_one_comm.1 i⟩, ratLog (aevalInProof_4 fun u w => ?_) m ?_ c, e⟩
  · exact (e _).trans (((denProdPos D).lie _ u w).trans (congrArg₂ _ (e u).symm (e w).symm))
  · exact Set.mem_of_eq_of_mem (e _) ((denProdPos D).mem _ _ m)

theorem finInf (l : D.n ≤ n) {c : ℝ} (hc : 14 + 10 * n ≤ c) (hp : p ∈ D.X) (a : v ∈ laurentSeries D.n) (h : MvPolynomialValuationCondition v) {m : ℕ}
    (z : m ≠ 0 → v ≠ 0) (q : (6 * m) ^ 2 * 𝐐[D, p] v v ≤ 1) (k : submoduleResidueField D 1 y p) :
    ((m + 1 : ℕ) : ℕ∞) ≤ {γ ∈ D.subMembership 3 | submoduleResidueField D c (arithmeticAction γ y) p}.encard := by
  choose γ g e using fun j : ℕ => aevalIdentity (laurentSeriesMembership_2 (c := j) ⟨j, rfl⟩ a) (h.smImpl j)
  have C := addBound_2 hp
  simp only [smul_smul] at e
  rw [← Finset.card_range (m + 1), ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := γ) (fun j r => ⟨g j, (subringIdealIdentity (g j)).2 y k.1, ?_⟩) fun i r j r' u => by_contra fun ne => ?_
  · have r' : (j : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 r))
    have k1Impl := (idealIdentity_4 _ _ _).trans_le k.2
    have k2Impl := C.addIdentity_46 (y - p) p
    have k3 : ∀ u, 𝐐[D, p] ⁅(6 * j : ℝ) • v, u⁆ ⁅(6 * j : ℝ) • v, u⁆ ≤ 𝐐[D, p] u u := fun u => (C.mvPowerSeriesDvdDiagonal _ _).trans
      (mul_le_of_le_one_left (C.valueNonneg_12 _) ((matrixIdentity_39 _ _).trans_le (le_trans (by have := C.valueNonneg_12 v; gcongr) q)))
    have n' : (D.n : ℝ) ≤ n := Nat.cast_le.2 l
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [sub_add_cancel] at k2Impl
    rw [← idealIdentity_4, e, existsElimAlgebraicIndependent (h.smImpl _), add_sub_right_comm, add_sub_right_comm]
    refine (C.addIdentity_46 _ _).trans (le_trans ?_ (hc.trans (le_self_pow₀ (by linarith) two_ne_zero)))
    rw [matrixIdentity_39]
    linarith [C.addIdentity_46 (y - p) ⁅(6 * j : ℝ) • v, y⁆, k3 y, k3 ⁅(6 * j : ℝ) • v, y⁆, negMulNegMulAssocLe (yMemPts hp)]
  · have k1Impl : ∀ y : MatrixMvPolynomialCondition D.n ℝ, ⁅v, ⁅v, y⁆⁆ = 0 → ⁅v, y⁆ = 0 := fun y o => by
      have := (e i y).symm.trans (u ▸ e j y)
      simp only [existsElimAlgebraicIndependent (h.smImpl _), smul_lie, lie_smul, o, smul_zero, add_zero, add_right_inj] at this
      exact by_contra fun w => ne (by simpa using smul_left_injective ℝ w this)
    have := Finset.mem_range.1 r
    have := Finset.mem_range.1 r'
    exact z (by omega) (C.xEqZero_4 fun y => k1Impl y (k1Impl _ (h y)))

variable (D) in
def sumIdentity_73 (n : ℕ) (T : ℝ) (k : ℕ) (a : (MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ) × memPts D.n × (Fin D.n → ℤ)) : Prop := MatrixEncardCondition D a.1.2 a.2.1 T ∧ a.1.1 ∈ D.X ∧
  (∀ i, |(a.2.2 i : ℝ)| ≤ k + 1 ∧ 𝐐[D, a.1.1] (elimInProof_5 a.2.1 i) (elimInProof_5 a.2.1 i) ≤ Real.exp (-a.2.2 i) ^ 2 * T ∧
    (Real.exp (-a.2.2 i) * (elimInProof_5 a.2.1).repr a.1.1 i) ^ 2 ≤ T ^ (n + eeImpl n + 4)) ∧
  ∃ v ∈ laurentSeries D.n, MvPolynomialValuationCondition v ∧ (k ≠ 0 → v ≠ 0) ∧ 𝐐[D, a.1.1] v v ≤ Real.exp (-k) ^ 2 * T

theorem vandermondeEqProd (l : D.n ≤ n) {T' C : ℕ} {h : MatrixMvPolynomialCondition D.n ℝ} (s : subringMvPolynomial D T' C y x h) (u : T' ≤ T) : ∃ k P φ, sumIdentity_73 D n T k ((y, x), P, φ) := by
  obtain ⟨P, a, ψ, S, B, rfl⟩ := elimEqInl s
  replace B := B.mono u
  have t := B.2.1
  have m := (denProdPos D).mem h x B.1
  obtain ⟨o, ho⟩ := Finite.exists_max a
  have k1Impl : ∀ i, ψ (a i) ≤ ⌊ψ (a o)⌋₊ + 1 := fun i => (S.mono (ho i)).trans (Nat.lt_floor_add_one _).le
  have k2Impl : ∀ i (μ : ℝ), μ ≤ ψ (a (some i)) → 𝐐[D, inlInProof D h x] (elimInProof_5 P i) (elimInProof_5 P i) ≤ Real.exp (-μ) ^ 2 * T := fun i μ r =>
    (totalDegreeIffEval S (submoduleMembership_8 i) fun _ q => r.trans (S.mono q)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  refine ⟨⌊ψ (a o)⌋₊, P, fun i => ⌊ψ (a (some i))⌋, B, m, fun i => ?_, ?_⟩
  · obtain ⟨j, e1, e2⟩ := S.zMemSubmodule (some i)
    refine ⟨abs_le.2 ⟨?_, (Int.floor_le _).trans (k1Impl _)⟩, k2Impl i _ (Int.floor_le _), ?_⟩
    · have : -((⌊ψ (a o)⌋₊ : ℤ) + 1) ≤ ⌊ψ (a (some i))⌋ := Int.le_floor.2 (by push_cast; linarith [k1Impl j])
      exact_mod_cast this
    have r1 := (inlLeExp S j (e1 ▸ submoduleMembership_55 S i)).trans (mul_le_mul_of_nonneg_left ((B.evalIdentity_3 l).2 i) (sq_nonneg _))
    have r2 := (isTranscendenceBasisEqTrdeg m (inlInProof D h x) i).trans (mul_le_mul ((negMulNegMulAssocLe (yMemPts m)).trans (powBoundInProof_40 l t)) r1 ((addBound_2 m).valueNonneg_12 _) (by positivity))
    have addBound : Real.exp (-⌊ψ (a (some i))⌋) * Real.exp (-ψ (a j)) ≤ T ^ 2 := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 (show _ ≤ 1 by linarith [Int.lt_floor_add_one (ψ (a (some i)))])).trans ?_
      nlinarith [Real.exp_one_lt_d9]
    exact (mul_pow _ _ 2).trans_le (((mul_le_mul_of_nonneg_left r2 (sq_nonneg _)).trans_eq (by ring)).trans
      (forallFinTwoSignIdentityMap t le_rfl (powBoundInProof_67 t (by positivity) addBound) (sq_nonneg _)))
  by_cases z : ⌊ψ (a o)⌋₊ = 0
  · exact ⟨0, zero_mem _, fun _ => zero_lie _, fun w => absurd z w, by rw [map_zero]; positivity⟩
  have p := Nat.pos_of_floor_pos (Nat.pos_of_ne_zero z)
  have p' : a none < a o := lt_of_not_ge fun w => by
    have := S.mono w
    rw [S.z.1, S.z.2.1] at this
    linarith
  rcases o with _ | i
  · exact absurd p' (lt_irrefl _)
  refine ⟨_, elimMemLaurentSeries i, fun w => (elimInProof_5 P).ext_elem fun j => by_contra fun r => ?_, fun _ => (elimInProof_5 P).ne_zero i, k2Impl i _ (Nat.floor_le p.le)⟩
  have := bBound.1 (S.F.colIdentity _ _ _ (submoduleMembership_8 i) _ (S.F.colIdentity _ _ _ (submoduleMembership_8 i) _ (S.F.colIdentity _ _ _ (submoduleMembership_8 i) w (bBound.2 fun j _ =>
    show -a (some i) ≤ _ by
      obtain ⟨k, e, -⟩ := S.zMemSubmodule (some j)
      linarith [ho k])))) j (by simpa using r)
  linarith [ho (some j), S.z.1]

theorem arithmeticActionMembership_13 (l : D.n ≤ n) (t : 2 ≤ T) (k : ℕ) : ∃ S : Finset (MatrixMvPolynomialCondition D.n ℝ),
    (S.card : ℝ) ≤ T ^ (e2 n + (eeImpl n + 3 * n + 6 + 3) * n) * (2 * (k + 1) + 3) ^ n ∧ (∀ p ∈ S, ∃ a, sumIdentity_73 D n T k a ∧ a.1.1 = p) ∧
      ∀ a, sumIdentity_73 D n T k a → ∃ γ ∈ D.subMembership 3, ∃ p ∈ S, submoduleResidueField D 1 (arithmeticAction γ a.1.1) p := by
  classical
  have p : ∀ i, 0 ≤ T ^ i := pow_nonneg (by linarith)
  obtain ⟨S, c1, c2⟩ := idealInclusion l t (A := {a // sumIdentity_73 D n T k a}) (ι := Fin D.n ⊕ Fin D.n) (·.1.1.2) (·.1.2.1) (·.2.1)
    (fun a => Sum.elim (fun i => T ^ (n + 1) * Real.exp (-a.1.2.2 i) * (elimInProof_5 a.1.2.1).repr a.1.1.1 i) (a.1.2.2 ·))
    (N := Sum.elim (fun _ => T ^ (eeImpl n + 3 * n + 6)) fun _ => k + 1) (Sum.forall.2 ⟨fun _ => p _, fun _ => k.cast_add_one_pos.le⟩)
    fun a => Sum.forall.2 ⟨fun i => differentiableOnIdentity t (le_trans (le_of_eq (by rw [Sum.elim_inl]; ring))
      (forallFinTwoSignIdentityMap t (powBoundInProof_67 t (p _) (le_refl (T ^ (n + 1)))) (a.2.2.2.1 i).2.2 (sq_nonneg _))) (by omega), fun i => (a.2.2.2.1 i).1⟩
  refine ⟨S.image (·.1.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun q m => ?_, fun a s => ?_⟩
  · rw [Fintype.prod_sum_type, ← mul_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (forallFinTwoSignIdentityMap t le_rfl (powBoundInProof_458 t _ l) (by positivity)) (idealBound (by linarith [k.cast_nonneg (α := ℝ)]) l) (by positivity) (p _)
  · obtain ⟨a, -, e⟩ := Finset.mem_image.1 m
    exact ⟨_, a.2, e⟩
  obtain ⟨⟨a', s'⟩, m, v, q⟩ := c2 ⟨a, s⟩
  dsimp only at v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, (subringIdealIdentity v).2 _ s.2.1, (idealIdentity_4 _ _ _).ge.trans (mBound_2 s'.2.1 (P := a'.2.1) (sq_nonneg _)
    (R := fun i => T ^ (n + 1) * Real.exp (-a'.2.2 i)) (fun i => ?_) fun i => ?_).2⟩
  · have e : (a'.2.2 i : ℝ) = a.2.2 i := aEqB_37 ⟨_, rfl⟩ ⟨_, rfl⟩ (q (.inr i))
    have := q (.inl i)
    simp only [Sum.elim_inl, ← e] at this
    rwa [arithmeticAction, elimIdentity_37]
  · have := mul_le_mul_of_nonneg_left ((subgroupEquivEval l t (p 1) le_rfl).trans (idealBound t (Nat.le_add_right _ 1))) (sq_nonneg (Real.exp (-a'.2.2 i)))
    exact (mul_le_mul_of_nonneg_left (s'.2.2.1 i).2.1 (sq_nonneg _)).trans ((le_of_eq (by ring)).trans (this.trans_eq (by ring)))

theorem integralIdentity (u : CardMatrixConditionCondition) : ValuationSubringContainsSpecial := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 0 n
  obtain ⟨r, hr⟩ := powerSeriesEqTeichmuller n
  refine ⟨(c + 1) * (e2 n + (eeImpl n + 3 * n + 6 + 3) * n + 4 + r) + (14 + 10 * n), fun D X l s d => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D X l s d l
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (X + 2) ^ (c + 1) := ⟨_, rfl⟩
  have t : 2 ≤ T := hT ▸ Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero)
  have t0 : 0 < T := by linarith
  choose S s1 s2 s3Impl using arithmeticActionMembership_13 l t
  obtain ⟨p, m, e1, e2', e3Impl⟩ := cardOnePoint_2 S (fun k => ⌊Real.exp k / (6 * T)⌋₊ + 1) D.y₀ fun K => le_trans (by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a : (((⌊Real.exp k / (6 * T)⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ T ^ 4 * Real.exp (-k) := by
      refine (inv_anti₀ (by positivity) ((Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ _).symm)).trans ?_
      rw [inv_div, Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ zero_le_two t 3]) (by positivity)
    exact (mul_le_mul (s1 k) a (by positivity) (by positivity)).trans_eq (by ring))
      (forallFinTwoSignIdentityMap t (le_refl (T ^ (e2 n + (eeImpl n + 3 * n + 6 + 3) * n + 4))) ((hr K).trans (pow_le_pow_left₀ zero_le_two t r))
        (Finset.sum_nonneg fun _ _ => by positivity))
  refine ⟨p, m, fun y hy => ?_, fun i => ?_, fun s => (e3Impl s).trans ?_⟩
  · obtain ⟨T', -, -, t2, x, h, g⟩ := u y hy
    obtain ⟨k, P, φ, w⟩ := vandermondeEqProd l g (T := T) (hT ▸ le_trans (by exact_mod_cast t2) (idealBound Y c.le_succ))
    obtain ⟨γ, a, q, b, w⟩ := s3Impl k _ w
    obtain ⟨i, rfl, e⟩ := e1 k q b
    exact ⟨γ, a, i, e ▸ Nat.succ_pos _, w⟩
  · rcases e2' i with ⟨a, b⟩ | ⟨k, a, b⟩
    · exact ⟨a ▸ mem_connectedComponentIn D.mem, fun _ _ => by simp [b]⟩
    obtain ⟨w, ⟨-, a1, -, v, a2, a3, a4Impl, ackBound_2⟩, e⟩ := s2 k _ a
    rw [e] at a1 ackBound_2
    rw [b]
    refine ⟨a1, fun y => finInf l (by exact_mod_cast Nat.le_add_left _ _) a1 a2 a3 (fun z => a4Impl fun o => z ?_) ?_⟩
    · rw [o, Nat.cast_zero, Real.exp_zero, Nat.floor_eq_zero, div_lt_one (by positivity)]
      linarith
    · have f := Nat.floor_le (show 0 ≤ Real.exp k / (6 * T) by positivity)
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left f (by norm_num)) 2) ackBound_2 ((addBound_2 a1).valueNonneg_12 _)
        (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (inv_le_one_of_one_le₀ (show 1 ≤ T by linarith)))
      rw [Real.exp_neg]
      field_simp
  · rw [hT, ← pow_mul]
    exact idealBound Y (Nat.le_add_right _ _)

theorem subFinrank_2 : ValuationSubringMatrixCondition_3 := fun _ _ => integralIdentity

end PureShimura.InvariantKernel.U
