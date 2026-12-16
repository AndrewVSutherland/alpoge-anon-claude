import P.TranscendenceValuations.CurveOrbitPoints.RegSumPair
import P.TranscendenceValuations.ProjectiveEndomorphisms.MemRangeAlgebraMapIffFixedForallFinTwo
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLineStatements
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial ProjectiveLineDynamics
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def HFCondition (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)), (∀ x ∈ T, IsPreperiodicPt f x) → T.card ≤ B
omit [NumberField K] in
theorem existsAdjoinRange {de B : ℕ} (pp : HFCondition K de B) (f : ProjectiveLineEndomorphism K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.arithmeticActionImpl (homogeneousCoords x) = c • homogeneousCoords x') (V : Finset (subfieldInProof K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (homogeneousCoords x) F = 0 → aeval (up (homogeneousCoords x)) F = 0 := fun F s =>
      (aevalIdentity_91 (Algebra.ofId K (subfieldInProof K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.no_common_zero (up (homogeneousCoords x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.arithmeticActionImpl^[n] (homogeneousCoords x) = s • homogeneousCoords (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨mvPolynomialIdentity_14 f.isHomogeneous_F s _, mvPolynomialIdentity_14 f.isHomogeneous_G s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem existsLst (P : Pt k 2) (O : PlaceImpl k P.Φ) : ∃ x, Lst O x :=
  let ⟨_, h⟩ := vNotMemS {O}
  (valuationEqOne_2 P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem valuationIdentityIdentity_115 (P : Pt k 2) (O : PlaceImpl k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < aevalIdentity_3 k P.Φ) : ∃ a, CoeffEvalCondition O a ∧ O.valuationIdentity a = -l :=
  let ⟨_, hx⟩ := existsLst P O
  by_contra fun n => (completionIdentity hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def subringInProof_45 (P : Pt k 2) : Prop := ∀ (O : PlaceImpl k P.Φ) a, CoeffEvalCondition O a → O.valuationIdentity a ≠ -1
theorem addEqOne {P : Pt k 2} (h : ¬ subringInProof_45 P) : aevalIdentity_3 k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (aevalIdentityIdentity_94 ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem lstIdentity {P : Pt k 2} (h : ¬ subringInProof_45 P) (O : PlaceImpl k P.Φ) : ∃ x, Lst O x ∧ O.valuationIdentity x = -1 :=
  let ⟨a, r, e⟩ := valuationIdentityIdentity_115 P O 1 (by rw [addEqOne h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem valuationIdentityEqZero_18 {P : Pt k 2} (h : ¬ subringInProof_45 P) {v₀ v₁ : PlaceImpl k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, Lst v₁ u ∧ v₁.valuationIdentity u = -1 ∧
    v₀.valuationIdentity u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.valuationIdentity u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := lstIdentity h v₁
  obtain ⟨c, hc⟩ := v₀.bNeMvPolynomial (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.intermediateFieldGt c
  obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (x - algebraMap k _ c)
  rw [v₀.valuationIff_3 a0] at hc
  rw [a1.reg.finsuppIdentity_4, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((valuationIdentityIff_5 v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem squarefreePull {P : Pt k 2} (n : subringInProof_45 P) {O : PlaceImpl k P.Φ} {x y : P.Φ} {p q r : k} (hx : Lst O x) (h2 : O.valuationIdentity x = -2)
    (h3 : O.valuationIdentity y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (z1Impl : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun z2Impl => by
  have y0Impl : y ≠ 0 := fun e => by simp [e] at h3
  have SubmoduleMatrixCondition_2 := congrArg (algebraMap k P.Φ) z1Impl
  have DerivationMvPowerSeriesCondition := congrArg (algebraMap k P.Φ) z2Impl
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at SubmoduleMatrixCondition_2 DerivationMvPowerSeriesCondition
  obtain ⟨-, logLeSubmodule, xNeZeroIsHomogeneousXNotMem⟩ := hx.intermediateFieldGt a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + SubmoduleMatrixCondition_2 + (x - algebraMap k P.Φ a) * DerivationMvPowerSeriesCondition
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (valuationIdentityIff_5 u le_rfl).2 ?_) (by rw [O.valuationIdentityIdentity_2 y0Impl xNeZeroIsHomogeneousXNotMem]; omega)
  have := (valuationIdentityIff_5 u le_rfl).1 ((hx.intermediateFieldGt (-p - 2 * a)).1.reg u hu)
  rw [← id, u.orderIdentity_3] at this
  omega
theorem cNeAlgebraMap_2 {Φ : Type} [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ] {a b : Φ} (O : PlaceImpl k Φ) (a0 : a ≠ 0) (b0Impl : b ≠ 0)
    (h : ∀ v, v ≠ O → v.valuationIdentity a = v.valuationIdentity b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : CoeffEvalCondition O (a / b) := fun v hvImpl => (valuationIdentityIff_5 v le_rfl).2 (by rw [v.valuationIdentityIdentity_2 a0 b0Impl, h v hvImpl, sub_self])
  have h2 := CoeffEvalCondition.le (O := O) (a := b / a) fun v hvImpl => (valuationIdentityIff_5 v le_rfl).2 (by rw [v.valuationIdentityIdentity_2 b0Impl a0, h v hvImpl, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.valuationIdentityIdentity_2 b0Impl a0] at h2; rw [O.valuationIdentityIdentity_2 a0 b0Impl]; omega)
  exact ⟨c, fun s => div_ne_zero a0 b0Impl (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ b0Impl]⟩
end

variable {P P' : Pt (subfieldInProof K) 2} {f : FunctionFieldHeights.EncPrimrecCondition (subfieldInProof K) 2}
theorem submoduleMatrix_2.idealMemAdjoin {O : PlaceImpl (subfieldInProof K) P.Φ} (hO : submoduleMatrix_2 P O) {σ : subfieldInProof K ≃ₐ[K] subfieldInProof K} {τ : P.Φ →+* P.Φ} (t : subgroupInProof P σ τ) {y : P.Φ}
    (h : CoeffEvalCondition O y) : CoeffEvalCondition O (τ y) := fun v hvImpl => h (t.natDegreeNeEval_2 v) fun e => hvImpl (PlaceImpl.sIdentity_3 fun u hu => by
  obtain ⟨u, rfl⟩ := t.surjectiveMvPolynomial u
  rw [hO.oneLeFinrank t, ← e]
  exact hu)

theorem subIdentity_227 (d : logDet P') (n' : subringInProof_45 P') {O : PlaceImpl (subfieldInProof K) P'.Φ} {x y : P'.Φ} {p q r : subfieldInProof K} (mvPolynomialInProof_117 : submoduleMatrix_2 P' O)
    (hx : LstSubgroupCondition P' O x) (h2 : O.valuationIdentity x = -2) (hy : CoeffEvalCondition O y) (h3 : O.valuationIdentity y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : subfieldInProof K ≃ₐ[K] subfieldInProof K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have y0Impl : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have k1Impl : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at k1Impl
  have k2Impl : O.WithTopCondition (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.valuationIdentity_16 x).smul q').add ((O.algebraMapInProof_4 r').mono (by omega))
  have k3 : p' ≠ 0 → O.valuationIdentity ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.orderIdentity_2 ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.algebraMapEqZero, O.orderIdentity_3, h2] at s1
    rw [k1Impl, (addNeValuationIdentity_2 (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (k2Impl.mono (by omega))).2]
    omega
  have k4 : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : CoeffEvalCondition O (τ y - y) := fun v hvImpl => (mvPolynomialInProof_117.idealMemAdjoin t hy v hvImpl).intermediateFieldGt (hy v hvImpl)
    have r2 : CoeffEvalCondition O (τ y + y) := fun v hvImpl => (mvPolynomialInProof_117.idealMemAdjoin t hy v hvImpl).add (hy v hvImpl)
    have g0Impl : O.WithTopCondition y (-3) := h3 ▸ O.valuationIdentity_16 y
    have g1 := (valuationIdentityIff_5 O (by omega)).1 (((mvPolynomialInProof_117.oneLeFinrank t _ _).2 g0Impl).intermediateFieldGt g0Impl)
    have g2 := (valuationIdentityIff_5 O (by omega)).1 (((mvPolynomialInProof_117.oneLeFinrank t _ _).2 g0Impl).add g0Impl)
    have continuousLinearMapInProof : ¬ (O.WithTopCondition (τ y - y) (-2) ∧ O.WithTopCondition (τ y + y) (-2)) := fun z => by
      have z1Impl := (z.2.intermediateFieldGt z.1).smul (2 : subfieldInProof K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (subfieldInProof K), inv_smul_smul₀ two_ne_zero, O.valuationIff_3 y0Impl] at z1Impl
      omega
    rw [valuationIdentityIff_5 O (by omega), valuationIdentityIff_5 O (by omega)] at continuousLinearMapInProof
    have subgroupInProof_2 := O.orderIdentity_2 (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at k1Impl
      rw [← k1Impl, O.valuationIff_3 s] at k2Impl
      omega
    · have := k3 z
      omega
  have k5 : p' = 0 := by_contra fun s => by simpa [k4] using k3 s
  rw [k4, k5, map_zero, zero_mul, zero_add] at k1Impl
  have k6 : q' = 0 := by_contra fun s => by simpa [← k1Impl] using (hx.1.existsDifferentiableOnMetric s r').1.neg
  exact ⟨k5, k6, by simpa [k6] using k1Impl.symm⟩

theorem matrixMapApplyGt (p q r : K) (h : ∀ a : subfieldInProof K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : ProjectiveLineEndomorphism K 4, ψ.arithmeticActionImpl ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.arithmeticActionImpl ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [ProjectiveLineEndomorphism.arithmeticActionImpl], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : subfieldInProof K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (subfieldInProof K) p + 2 * a) * z.2)))
  · simp only [ProjectiveLineEndomorphism.arithmeticActionImpl, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem cardLeAdd_18 {B : ℕ} (pp : HFCondition K 4 B) (o : Over f P' P) (d : logDet P') (n' : subringInProof_45 P') (n : subringInProof_45 P)
    (hχ : 0 ≤ aevalIdentity_3 (subfieldInProof K) P'.Φ) (w : PlaceImpl (subfieldInProof K) P.Φ) (S : Finset (PlaceImpl (subfieldInProof K) P'.Φ))
    (hS : ∀ v ∈ S, submoduleMatrix_2 P' v ∧ finrankBound o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra factorialBound
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨mvPolynomialInProof_117, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, x2Impl⟩ := valuationIdentityIdentity_115 P' O 2 (by omega)
  obtain ⟨y₀, y1Impl, y2⟩ := valuationIdentityIdentity_115 P' O 3 (by omega)
  obtain ⟨x, hx, powBoundInProof_2⟩ := existsCommuteStab mvPolynomialInProof_117 ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ x2Impl.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v hvImpl => (hS v (Finset.mem_of_mem_erase hvImpl)).1
  have h2 : O.valuationIdentity x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := valuationIdentityEqAlgebraMap_2 hx.1 h2 y1Impl y2
  have fx := subIdentity_227 d n' mvPolynomialInProof_117 hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, q1Impl, q2Impl⟩ := matrixMapApplyGt p q r (squarefreePull n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := existsLst P (finrankBound o.φ O)
  obtain ⟨V, Vleft, Vright⟩ := hx.1.lNeCard powBoundInProof_2 (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, specInProof⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, finrankBound o.φ v = finrankBound o.φ O ∧ subringInProof_10 v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, finrankBound o.φ v = finrankBound o.φ O ∧ subringInProof_10 v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((heightOneSpectrumEqAsIdeal_2 o.φ (finrankBound o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | subringInProof_10 v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (subfieldInProof K)).injective
          (subringInProof_10.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine Vleft.not_ge (existsAdjoinRange pp ψ ((specInProof.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, q1Impl.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (q2Impl a).trans (by simp [c0, homogeneousCoords])⟩
    have ofNatCond := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', k1Impl, k2Impl, k3, k4, k5, k6⟩ := adjoinIdentity_2 n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (subfieldInProof K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have frameInProof_6 := finrankBoundIdentity_39 o.φ k1Impl (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm k3 k4
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ ofNatCond]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (subfieldInProof K)) hb
      have s0 := (map_ne_zero (algebraMap K (subfieldInProof K))).2 ofNatCond
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (k6.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, frameInProof_6.trans hv', k5⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (q2Impl a).trans ?_⟩
    rw [← hb]
    simp [homogeneousCoords]
    ring
  · obtain ⟨v, hvImpl, s⟩ := Vright c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase hvImpl)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem cardLeAdd_22 {B : ℕ} (pp : HFCondition K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (subfieldInProof K)) F) (o : Over f P' P)
    (d' : logDet P') (d : logDet P) (n' : ¬ subringInProof_45 P') (n : ¬ subringInProof_45 P) {v₀ v₁ : PlaceImpl (subfieldInProof K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, finrankBound o.φ v = finrankBound o.φ v₀ → v = v₀) (h₁ : ∀ v, finrankBound o.φ v = finrankBound o.φ v₁ → v = v₁) (w : PlaceImpl (subfieldInProof K) P.Φ)
    (S : Finset (PlaceImpl (subfieldInProof K) P'.Φ)) (hS : ∀ v ∈ S, submoduleMatrix_2 P' v ∧ finrankBound o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra factorialBound
  have off : ∀ {s}, (∀ v, finrankBound o.φ v = finrankBound o.φ s → v = s) → s ∉ S ∧ comapDistinct o.φ s = finrankLeMinpoly o.φ := fun {s} h =>
    ⟨fun hs => factorialBound ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← iocEqRange_3 o.φ (finrankBound o.φ s), Finset.sum_eq_single_of_mem s (pairIff.2 rfl)
        fun v hvImpl e => absurd (h v (pairIff.1 hvImpl)) e]⟩
  have e2 : 2 ≤ finrankLeMinpoly o.φ := by
    have a := Finset.card_le_card (show S ⊆ detLogIff o.φ w from fun v hvImpl => pairIff.2 (hS v hvImpl).2)
    have b := Finset.card_nsmul_le_sum (detLogIff o.φ w) (comapDistinct o.φ) 1 fun v _ => comapDistinctPos _ v
    rw [iocEqRange_3, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → comapDistinct o.φ v = 1 := fun v a b => by
    have s := comapDistinctLeAevalIdentity o.φ {v, v₀, v₁}
    have := comapDistinctPos o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, addEqOne n, addEqOne n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v hvImpl => ne_of_mem_of_not_mem (a := v) hvImpl (off h₀).1
  have n1 := fun v hvImpl => ne_of_mem_of_not_mem (a := v) hvImpl (off h₁).1
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ : ∃ u, Lst v₁ u ∧ v₁.valuationIdentity u = -1 ∧ v₀.valuationIdentity u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.valuationIdentity u = 0) ∧ subringInProof_10 O u 1 := by
    obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := valuationIdentityEqZero_18 n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at primrecGtUnpair
    obtain ⟨c, hc : subringInProof_10 O u c⟩ := O.bNeMvPolynomial (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, depEqConstantCoeff, O.valuationIff_3 u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : PlaceImpl (subfieldInProof K) P'.Φ, v.valuationIdentity (algebraMap _ _ c⁻¹ * u) = v.valuationIdentity u := fun v => by
      rw [v.orderIdentity_2 ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.algebraMapEqZero, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.existsDifferentiableOnMetric (inv_ne_zero c0) 0).1, (s _).trans primrecGtUnpair,
      (s _).trans wittVector, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (algebraMapMemSubring O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at primrecGtUnpair
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := valuationIdentityEqZero_18 n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := cNeAlgebraMap_2 v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at z2Impl : o.φ z ≠ 0)
    (pow_ne_zero (finrankLeMinpoly o.φ) u0) fun v b => by
      rw [valuationIdentityEqComapDistinct, v.orderIdentity_3]
      by_cases a : v = v₀
      · rw [a, powMemAddSubmonoid, wittVector, (off h₀).2]
      · rw [finCasesExacts _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have rtImpl : ∀ v ∈ S, ∀ ζ, subringInProof_10 v u ζ → ζ ^ finrankLeMinpoly o.φ = 1 := fun v hvImpl ζ s => by
    have a := (algebraMapMemSubring O c).mul (hNLeT_2.pow (finrankLeMinpoly o.φ))
    rw [← hc, subringInProof_10, ← o.φ.commutes, ← map_sub, finrankBoundIff_3, (hS O hO).2, ← (hS v hvImpl).2, ← finrankBoundIff_3, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((algebraMapMemSubring v c).mul (s.pow _)).eq a)
  have existsCastSubmatrix : ∀ σ τ', subgroupInProof P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.valuationIdentity (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.surjectiveMvPolynomial (finrankBound o.φ v).valuationIdentity_2
      have s1 : v.valuationIdentity (τ' (o.φ s)) = _ := valuationIdentityEqComapDistinct o.φ (t'.natDegreeNeEval_2 v) s
      rw [specIdentity_2 hf o t' t, hs, valuationIdentityEqComapDistinct, un v a b, PlaceImpl.valuationIdentityEqOne] at s1
      have s2 : comapDistinct o.φ (t'.natDegreeNeEval_2 v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.natDegreeNeEval_2 v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : subringInProof_10 O (τ' u) 1 := by
      have s := ((hS O hO).1.oneLeFinrank t' _ _).2 hNLeT_2
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, subringInProof_10 O s 1 → subringInProof_10 O s' 1 → v₀.valuationIdentity s = v₀.valuationIdentity s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.valuationIdentity s = v.valuationIdentity s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := cNeAlgebraMap_2 v₁ (p.mvPolynomialIdentity one_ne_zero).1 (p'.mvPolynomialIdentity one_ne_zero).1 fun v hvImpl =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e hvImpl
      have := (e ▸ p).eq ((algebraMapMemSubring O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : subringInProof_10 O 1 1 := by simp [subringInProof_10]
    by_cases x₀ : t'.natDegreeNeEval_2 v₀ = v₀
    · exact .inl (one b hNLeT_2 (congrArg (PlaceImpl.valuationIdentity · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.natDegreeNeEval_2 v₀ = v₁
    · refine .inr (one (by simpa using b.mul hNLeT_2) e1 ?_ fun v p q => by rw [v.orderIdentity_2 t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.orderIdentity_2 t0 u0, show v₀.valuationIdentity (τ' u) = _ from congrArg (PlaceImpl.valuationIdentity · u) x₁, primrecGtUnpair, wittVector]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.valuationIdentityIffExp.symm) fun v p q => (a v p q).trans v.valuationIdentityIffExp.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at primrecGtUnpair
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : ProjectiveLineEndomorphism K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, Vleft, Vright⟩ := u1.lNeCard (m := 1) primrecGtUnpair.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : subfieldInProof K}, ζ ^ finrankLeMinpoly o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (valuePos_67 o.φ).ne'] at s
  have valueEqZero_27 : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := Vright ζ h; z0 (rtImpl v a ζ b)
  refine Vleft.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (existsAdjoinRange pp ψ
      (A := some '' (algebraMap K (subfieldInProof K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ finrankLeMinpoly o.φ = 1})))
      (((((Polynomial.nthRootsFinset (finrankLeMinpoly o.φ) (1 : subfieldInProof K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (valuePos_67 o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (valueEqZero_27 ζ h) - mul_inv_cancel₀ (valueEqZero_27 ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, ProjectiveLineEndomorphism.arithmeticActionImpl, homogeneousCoords, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hvImpl, s : subringInProof_10 v u ζ⟩ := Vright ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v hvImpl).1.oneLeFinrank t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases existsCastSubmatrix σ τ t with q | q
      · rw [q] at s1
        rw [subringInProof_10.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((subringInProof_10.mul s1 s).eq (by simp [q, subringInProof_10])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, rtImpl v hvImpl ζ s, e.symm⟩, rfl⟩, e⟩

end
end ProjectiveDynamics.C
