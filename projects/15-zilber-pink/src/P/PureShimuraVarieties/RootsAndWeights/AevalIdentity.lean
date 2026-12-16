import P.PureShimuraVarieties.RootsAndWeights.MvPolynomial
import P.PureShimuraVarieties.RootsAndWeights.MatchScalarsSmulRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)}

theorem mvPolynomialEqEven {π : ℤ} : #(mvPolynomialInProof_6 s I π) = #{m ∈ s | Even (primrecSucc I m + π)} := by
  rw [card_filter, mvPolynomialInProof_6, card_filter]
  exact sum_coe_sort s fun m => if Even (primrecSucc I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem castAddEqV [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem powEqZ_2 [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem prodEqSum_3 {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem aevalIdentity_12 : SubgroupEquivMvPolynomialCondition := by
  intro r A ϖ s col E η μ w hη valuationLePow I I' β π t
  classical
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : submoduleZMod_13 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => submoduleZMod_4 A ϖ s col b - (c b : ℂ) • (submoduleZMod_4 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [prodEqSum_3, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.aevalIdentity_12 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.submoduleZModIdentity_11 (t.aevalIdentity_12 b m).1
  have x2Impl : ∀ b ∈ β, submoduleZMod_4 A ϖ s col b * ((submoduleZMod_4 A ϖ s col b)ᵀ * submoduleZMod_4 A ϖ s col b) = submoduleZMod_4 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, inlGtInr, diagonalEqSubmoduleZMod (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.aevalIdentity_12 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have powBoundInProof_2 : ∀ b ∈ β, (submoduleZMod_4 A ϖ s col b)ᵀ * (submoduleZMod_4 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • ringHomEqSupport fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, powBoundInProof_2 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, inlGtInr, inlGtInr, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.aevalIdentity_12 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have hRLeY : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (x2Impl b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, x2Impl b m, powBoundInProof_2 b m, d, ← mul_assoc (submoduleZMod_4 A ϖ s col b) (submoduleZMod_4 A ϖ s col b),
      ← mul_assoc (submoduleZMod_4 A ϖ s col b)ᵀ (submoduleZMod_4 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have pointSubmodule_2 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, SubmoduleMatrixCondition A I u → SubmoduleMatrixCondition A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (submoduleZMod_4 A ϖ s col u) (submoduleZMod_4 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.colIdentity a a' (by omega)).trans (by simp [e]))
    have e := (t.aevalIdentity_12 b m).2.2.2 b' m' n
    have a := (t.aevalIdentity_12 b m).1
    have a' := (t.aevalIdentity_12 b' m').1
    simp only [Y, w.submoduleZModEqCol]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.existsCharZeroIsAlgClosed (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.existsCharZeroIsAlgClosed a' (by simp [e])).sub_right (((k _ _ a.existsCharZeroIsAlgClosed a'.existsCharZeroIsAlgClosed (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have matrixSumApply : ∀ {M N : PrimrecConstCondition s}, DiagonalMvPolynomialCondition E M → DiagonalMvPolynomialCondition E N → DiagonalMvPolynomialCondition E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have isBigOInProof : DiagonalMvPolynomialCondition E (1 : PrimrecConstCondition s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨mvPolynomialInProof, k1Impl⟩, k2Impl, k3, k4, k5⟩ : ∃ K K' : PrimrecConstCondition s, (K * K' = 1 ∧ DiagonalMvPolynomialCondition E K ∧ DiagonalMvPolynomialCondition E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → matrixInProof_2 (ofRealIdentity_4 A ϖ s col I₁) K K' ∧ matrixInProof_2 (ofRealIdentity_4 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : PrimrecConstCondition s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have rtImpl := fun b m => (t.aevalIdentity_12 b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, isBigOInProof, isBigOInProof, by simp⟩, by simp [matrixInProof_2], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 x2Impl powBoundInProof_2 hRLeY rtImpl ⊢
      obtain ⟨G, G', ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩ := ih c0.2 x2Impl.2 powBoundInProof_2.2 hRLeY.2
        (fun a m a' m' => pointSubmodule_2 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) rtImpl.2 x1.2
      have cg : Commute (Y b) G := (decayLog _).1 fun a m => pointSubmodule_2 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, primrecGtUnpair⟩ := gen c0.1 hRLeY.1 g0Impl cg
      have i := mulEqOne_57 c0.1 hRLeY.1 u
      have subalgebraMatrixOfReal : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have subInProof_14 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have vIdentity_4 : ∀ Y : PrimrecConstCondition s, DiagonalMvPolynomialCondition E Y → DiagonalMvPolynomialCondition E (kkImpl (c b) u Y) := fun Y a p q => add_mem (isBigOInProof p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) subInProof_14) (add_mem (one_mem _) (mul_mem subalgebraMatrixOfReal (pow_mem subInProof_14 2)))) (add_mem (a p q) (mul_mem subInProof_14 (matrixSumApply a a p q))))
      have normBoundInProof : DiagonalMvPolynomialCondition E (Y b) := fun p q => sub_mem (submoduleZModCol E p q) (mul_mem subalgebraMatrixOfReal (submoduleZModCol E q p))
      have c1 : Commute G (kkImpl (c b) u (Y b)) := mulIdentity_357 u cg.symm
      have c2 : G' * kkImpl (c b) u (-Y b) = kkImpl (c b) u (-Y b) * G' := mulIdentity_357 u (by
        rw [← mul_one (G' * _), ← g0Impl, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 g0Impl, one_mul])
      refine ⟨G * kkImpl (c b) u (Y b), kkImpl (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, g0Impl], matrixSumApply g1 (vIdentity_4 _ normBoundInProof),
        matrixSumApply (vIdentity_4 _ fun p q => neg_mem (normBoundInProof p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := diagonalEqSubmoduleZMod_2 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) hValuePos_3
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hValuePos_3 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, continuousLinearMapInProof, ← mul_assoc,
          show (kkImpl (c b) u (Y b))ᴴ = kkImpl (c b) u (Y b)ᴴ by simp [kkImpl], ← mulIdentity_357 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, submoduleZModIdentity_19, show (submoduleZMod_4 A ϖ s col b)ᵀᴴ = submoduleZMod_4 A ϖ s col b by rw [← submoduleZModIdentity_19, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := matrixInProof_457 c0.1 (w.lieSub _ (idealMembership_3 (rtImpl.1.mono l))) (w.lieSub _ (w.submoduleZModMemCol (rtImpl.1.mono l))) x1.1 powBoundInProof_2.1 x2Impl.1 u
        exact ⟨(subgroupInProof_2 I₁ l).1.mul a.1, a.2.mul (subgroupInProof_2 I₁ l).2⟩
      · rw [← mul_assoc, (decayLog T).1 a.2, mul_assoc, mulIdentity_357 u a.1, mul_assoc]
      · rw [← mul_assoc, (decayLog T).2 a.2, mul_assoc, mulIdentity_357 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, liftExistsNatGe Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (mulIdentity_357 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : kkImpl (c b) u (Y b) * Z = Z := by simp [kkImpl, add_mul, mul_assoc, primrecGtUnpair Z e]
        have := impLieMem Z (by simpa only [c1.mul_pow, pow_succ (kkImpl (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], primrecGtUnpair Z e, this.2⟩
  have hValuePos_43 := mul_eq_one_comm.1 mvPolynomialInProof
  have idealInProof_2 : ∀ i π, fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) * K = K' * fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) ∧ fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) * K' = K * fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((k3 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← mvPolynomialInProof, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, mvPolynomialInProof, mul_one]
    · have a := (t.aevalIdentity_12 b m).2.2.1 i
      have a' : Odd (primrecSucc (I' i) (-b)) := by simpa [primrecSucc] using a
      simp only [Y, w.submoduleZModEqCol, mul_sub, mul_smul_comm, mvPolynomialEqPrimrecSucc, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, fderivEqAdd U * fderivEqAdd V = fderivEqAdd V * fderivEqAdd U := fun _ _ => ddImpl _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨mvPolynomialInProof, k1Impl⟩, fun σ => ((k3 _).1 fun b m => ?_).symm, fun X m => ⟨(k2Impl I₁ l).1 X m, (k2Impl I₁ l).2 X m⟩⟩,
    fun C h => (k3 C).1 fun b m => h _ (sub_mem (idealMembership_3 (t.aevalIdentity_12 b m).1) (Submodule.smul_mem _ _ (w.submoduleZModMemCol (t.aevalIdentity_12 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : submoduleZMod_13 r, b ⬝ᵥ μ σ = 0 → Commute (submoduleZMod_4 A ϖ s col b) (ringHomEqSupport fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((submoduleZModIdentity_17 _).trans (by rw [e, zero_smul]))
    have e := (t.aevalIdentity_12 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.submoduleZModEqCol]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := k4 Z (castAddEqV mvPolynomialInProof (idealInProof_2 0 _) (idealInProof_2 1 _) (tt _ _) (mulEqOne_52 _) (mulEqOne_52 _) a0 a1)
    rw [mul_assoc K', (k3 Z).1 fun b m => (e b m).symm, ← mul_assoc K', hValuePos_43, one_mul] at a1
    obtain ⟨r1, -, addBound⟩ := subDistinct m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ addBound r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (mulDiagonalDiagonalMulEq (smul_right_injective _ (sq b k) c1) n)
      have z := (t.aevalIdentity_12 b k).2.1 _ ⟨σ, rfl⟩
      have c3Impl := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have ofNatCond := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.sNeMass, addBound.1, (t.aevalIdentity_12 b k).1.1] at c3Impl
      rw [w.sNeMass, addBound.1, (t.aevalIdentity_12 b k).1.existsCharZeroIsAlgClosed.1, mulVec_neg, dotProduct_neg] at ofNatCond
      rw [w.supportEqUpdate, ← w.derivMemW] at c3Impl ofNatCond ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i)) * Z = -(Z * fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [fderivEqAdd, diagonal_mul, Matrix.neg_apply, mul_diagonal, mvPolynomialIffEven] at this
    rw [← sub_add_cancel q.1 p.1, primrecSuccIdentity_7] at this
    simp only [add_assoc, Int.even_add (m := primrecSucc (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [mvPolynomialEqEven] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = mvPolynomialInProof_6 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = mvPolynomialInProof_6 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mvPolynomialIffEven]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨pairIdentity, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mvPolynomialIffEven] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (mvPolynomialInProof_6 s (I' 0) (π 0))ᶜ ∧ #W = #(mvPolynomialInProof_6 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← mvPolynomialEqEven, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (mvPolynomialInProof_6 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← pairIdentity, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (finrankLeMinpoly _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [inlGtInr, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have pairIdentity : ∀ p ∉ V 0, (inlGtInr (V 0) *ᵥ x) p = 0 := fun p h => by simp [inlGtInr, mulVec_diagonal, h]
  generalize inlGtInr (V 0) *ᵥ x = x at a b n pairIdentity
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, inlGtInr, mulVec_diagonal, h] using congrFun a p
  obtain ⟨g0Impl, g1⟩ := k5 (of fun p _ => x p) (powEqZ_2 mvPolynomialInProof (idealInProof_2 0 (π' 0)) (idealInProof_2 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, fderivEqAdd, h, pairIdentity]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, fderivEqAdd, h, f1]))
  rw [← g0Impl, ← mul_assoc, hValuePos_43, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (pairIdentity p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, ringHomEqSupport, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end PureShimura.MinusculeWeights
