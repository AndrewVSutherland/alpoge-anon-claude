import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraBounds.PolydiscPointCounting.FilterGeEqIicAntitone

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
open PureShimura PureShimura.Dt PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : Dt} {N : Fin a → MatrixMvPolynomialCondition D.n ℚ} {R : ℕ} {x y y' w : MatrixMvPolynomialCondition D.n ℝ}

theorem subringExtEqCastHom (z : V a) : ad D.L ℂ (subringExt N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [subringExt, sumIdentity_2, matrixMapSmulEq]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, comapIdentity, isAdicCompleteIdeal, Matrix.sum_apply]
theorem t3Impl (h : ConeConditionCastAddCondition R N) (z z' kInProof_2 : V a) : ad D.L ℂ (subringExt N z) * ad D.L ℂ (subringExt N z') * ad D.L ℂ (subringExt N kInProof_2) = 0 := by
  simp only [subringExtEqCastHom, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : ConeConditionCastAddCondition R N) (z z' : V a) : D.e2 (subringExt N (z + z')) = D.e2 (subringExt N z) * D.e2 (subringExt N z') := by
  have k : Commute (ad D.L ℂ (subringExt N z)) (ad D.L ℂ (subringExt N z')) := by
    rw [subringExtEqCastHom, subringExtEqCastHom]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← mulIdentity_3, (h.2.2 i j i).1, valueEqZero])
  show toFunInvFun_2 _ = toFunInvFun_2 _ * toFunInvFun_2 _
  rw [← addEqMul_5 k (t3Impl h _ _ _) (t3Impl h _ _ _)]
  simp only [subringExtEqCastHom, Pi.add_apply, add_smul, sum_add_distrib]
theorem aevalIdentity_5 (h : ConeConditionCastAddCondition R N) (hx : x ∈ D.X) {z z' : V a} (t : D.subringInProof_7 (subringExt N z) x y) : D.subringInProof_7 (subringExt N z') y y' ↔ D.subringInProof_7 (subringExt N (z' + z)) x y' := by
  have auImpl := fun z => (comapIdentityConnectedComponentIn D).1 (subringExt N z) ((pow_three' _).trans (t3Impl h z z z))
  have := (((comapIdentityConnectedComponentIn D).2.2 x hx).2.2.2 _ y (auImpl z) t).2.1 _ y' (auImpl z')
  rwa [← add h] at this
theorem dDvdT (hx : x ∈ D.X) : D.subringInProof_7 (subringExt N 0) x x := ⟨hx, by simp [subringExt, e2, valueEqZero]⟩
theorem ex (h : ConeConditionCastAddCondition R N) (psImpl : ∀ j, ElimInrCondition_2 (isAdicCompleteIdeal (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.subringInProof_7 (subringExt N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, dDvdT hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := psImpl j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (aevalIdentity_5 h hx t).1 (by simpa [subringExt, Pi.single_apply] using t')⟩
theorem existsEqNegOfNatSmul (c : ℂ) (r : Fin a → ℝ) : (subringExt N fun j => c * r j) = c • comapIdentity (U (isAdicCompleteIdeal ∘ N) r) := funext fun i => by
  simp [subringExt, U, comapIdentity, mul_sum, mul_assoc]
theorem submoduleInProof_36 {r : Fin a → ℝ} : ComapIdentitySubmoduleCondition_2 (isAdicCompleteIdeal ∘ N) r x y ↔ D.subringInProof_7 (subringExt N fun j => I * r j) x y := by rw [existsEqNegOfNatSmul, ComapIdentitySubmoduleCondition_2]
theorem appLeStep (l : D.n ≤ X) (h : Bd X k (D.summableGtExp y)) (v : MatrixMvPolynomialCondition D.n ℂ) : isSaturatedComapDistinct D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem comapIdentityIdentity_19 : isSaturatedComapDistinct D y (comapIdentity w) = w ⬝ᵥ D.summableGtExp y *ᵥ w := by rw [isSaturatedComapDistinct, ← comapIdentityEqOfReal]; simp [dotProduct, comapIdentity]
theorem flipCondition (k1Impl : submoduleMatrix_9) (s1 : matrixInProof_59) (g : MatrixMvPolynomialMatrixZeroLocus D R) (r : R ≤ X) {e h f : MatrixMvPolynomialCondition D.n ℝ} (idealInProof_2 : ConstVarSaturationData e h f) (evalIdentity_4 : ElimInrCondition_2 e) (n1 : ‖e‖ ≤ X) (n2Impl : ‖h‖ ≤ X)
    (toNNRealSubmodule : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : Bd X 5 (D.summableGtExp x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.subringInProof_7 (I • comapIdentity (t • e)) x y) {c : ℤ} (matrixInProof_104 : DetSubmoduleCondition h c w)
    (powBoundInProof_3 : ElimInlCondition X 1 w) : (w ⬝ᵥ D.summableGtExp y *ᵥ w) * (1 + t) ^ c ≤ iteratedTower 6 X := by
  rw [show I • comapIdentity (t • e) = (I * t) • comapIdentity e from funext fun i => by simp [comapIdentity, mul_assoc]] at tr
  have b : ContainsSpecialLinearImpl X := le_trans g.smImpl.1 r
  have powBoundInProof_43 : X ≤ X ^ 8 := (pow_one X).symm.trans_le (mulIdentity_5 b (by decide))
  have powBoundInProof_63 : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 powBoundInProof_43
  have pointSubmoduleLePow := xBound 5 X
  have nb : iteratedTower 4 (X ^ 8) * X ^ 2 ≤ iteratedTower 6 X := ((Nat.mul_le_mul ((recPowLePowRightLe 4 (powBoundInProof_23 b)).trans_eq (addIdentity_15 4 1 X).symm)
    (Nat.pow_le_pow_left pointSubmoduleLePow 2)).trans_eq (pow_succ' ..).symm).trans ((mulIdentity_5 (le_trans b pointSubmoduleLePow) (by decide)).trans (powBoundInProof_23 (le_trans b pointSubmoduleLePow)))
  rw [← comapIdentityIdentity_19]
  refine (s1 D _ _ _ _ _ t (le_trans b powBoundInProof_43) (castLeSubmodule_2 g.smImpl.2 (r.trans powBoundInProof_43)) (yMemPts tr.1) idealInProof_2 (n1.trans powBoundInProof_63) (n2Impl.trans powBoundInProof_63) (toNNRealSubmodule.trans powBoundInProof_63) t0
    (fun v => ((k1Impl D R _ g idealInProof_2.1 evalIdentity_4 t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (appLeStep (g.smImpl.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ matrixInProof_104).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (powBoundInProof_3 r).trans_eq (pow_one _)
theorem triImpl {e h f : MatrixMvPolynomialCondition D.n ℚ} (t : ConstVarSaturationData e h f) : ConstVarSaturationData (isAdicCompleteIdeal e) (isAdicCompleteIdeal h) (isAdicCompleteIdeal f) :=
  ⟨lIdentity t.1, by rw [matrixIdentityMapNegEq_2, t.2.1], by rw [matrixIdentityMapNegEq_2, t.2.2.1]; ext; simp [isAdicCompleteIdeal], by rw [matrixIdentityMapNegEq_2, t.2.2.2]; ext; simp [isAdicCompleteIdeal]⟩
theorem ofRealIdentity_14 (k1Impl : submoduleMatrix_9) (s1 : matrixInProof_59) (hg : subgroupSubalgebra) (sl : ColIdentityCondition) (g : MatrixMvPolynomialMatrixZeroLocus D R) (nlImpl : ConeConditionCastAddCondition R N) (psImpl : ∀ j, ElimInrCondition_2 (isAdicCompleteIdeal (N j)))
    {t : Fin a → ℝ} (analyticAtGtPolynomial : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (ofRealMulVec : ‖x‖ ≤ R) (tr : D.subringInProof_7 (subringExt N fun j => I * t j) x y) :
    subringInProof_35 (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.smImpl.1 g.smImpl.2 nlImpl psImpl
  have r : R < A 1 R := lt_ack_right 6 R
  have addBound : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : ContainsSpecialLinearImpl X := le_trans g.smImpl.1 r.le
  have b' : 65536 ≤ X := b
  have smImpl : MatrixDerivationCondition D.L X := castLeSubmodule_2 g.smImpl.2 r.le
  have n := smImpl.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have x2Impl : (X : ℝ) ^ 2 ≤ iteratedTower 2 X := subInProof_7 b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ iteratedTower 2 X := by nlinarith [starIdentity b]
  have bp : Bd X 1 (SiegelModularVarieties.matrixInProof_33 P) := fun i j => adjoinEqA (sp i j)
  have evalIdentity_4 : ∀ k, ElimInrCondition_2 (U (isAdicCompleteIdeal ∘ N) (subMemSubmodule k)) := fun k w i x hx => existsEqNegOfNatSmul w (subMemSubmodule k) ▸ ex nlImpl psImpl hx _ fun j => by
    rw [subMemSubmodule]; split_ifs <;> simpa using i
  have idealInProof_2 : ∀ k, ConstVarSaturationData (U (isAdicCompleteIdeal ∘ N) (subMemSubmodule k)) (isAdicCompleteIdeal (h k)) (isAdicCompleteIdeal (f k)) := fun k => euImpl N k ▸ triImpl (H k).1
  have matrixInProof_104 : ∀ m i, DetSubmoduleCondition (isAdicCompleteIdeal (h m)) (l m i) ((SiegelModularVarieties.matrixInProof_33 P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [isAdicCompleteIdeal, zeroLocusGt, SiegelModularVarieties.matrixInProof_33]
  have x0 := xBound 2 X
  have s : BsImpl (iteratedTower 2 X) (isAdicCompleteIdeal ∘ N) (fun k => isAdicCompleteIdeal (h k)) (SiegelModularVarieties.matrixInProof_33 P) (SiegelModularVarieties.matrixInProof_33 P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, castLeSubmodule_2 smImpl x0, mul_nonsing_inv _ (by rw [vandermondeGtDet]; exact (Int.cast_ne_zero.2 d).isUnit), matrixInProof_104, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (subInProof_7 b (by nlinarith)), (bp.fderivIdentity b n d).up (subInProof_7 b (by nlinarith)),
      (fderivIdentityMem b smImpl).up (subInProof_7 b (by nlinarith)),
      fun k => (instValuationSubringMax (sh k)).trans x1⟩, fun x hx r => ⟨fun tendstoGtAtTop => (ex nlImpl psImpl hx (fun j => I * r j) fun j => by simpa using tendstoGtAtTop j).imp
        fun _ t => submoduleInProof_36.2 t, fun y t r' y' => by simpa only [submoduleInProof_36, Pi.add_def, Complex.ofReal_add, mul_add] using aevalIdentity_5 nlImpl hx (submoduleInProof_36.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (iteratedTower 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (flipCondition k1Impl s1 g (r.le.trans (x0.trans c)) (idealInProof_2 k) (evalIdentity_4 k) ((isUnitIffEval (nlImpl.1.trans r.le) (fun j => (instValuationSubringMax (nlImpl.2.1 j)).trans r') k).trans (x2Impl.trans c'))
         
          (((instValuationSubringMax (sh k)).trans x1).trans c') (((instValuationSubringMax (sf k)).trans x1).trans c') hx m t0 (by rwa [ComapIdentitySubmoduleCondition_2, unitsEqMul_2] at tr) (matrixInProof_104 k i)
            fun r => bp.up ((subInProof_7 b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (idealInProof_2 k) (evalIdentity_4 k)⟩
  have v := s.all hx ((mulSumProdUnivTwo b smImpl bp (ofRealMulVec.trans (by linarith))).up (subInProof_7 b (by nlinarith))) (normLeSingle analyticAtGtPolynomial t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (submoduleInProof_36.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans addBound)), (s.up (xBound _ _)).fin v ?_⟩
  rw [← addIdentity_15, ← addIdentity_15]
  exact (ackBound_17 (by have := nlImpl.1; omega)).trans addBound
theorem fixedFieldMemIcc (k1Impl : submoduleMatrix_9) (s1 : matrixInProof_59) (hg : subgroupSubalgebra) (sl : ColIdentityCondition) : NumberFieldSubmoduleCondition := fun D R a N g nlImpl psImpl t t0 x hx ofRealMulVec y tr =>
  ofRealIdentity_14 (N := N ∘ Tuple.sort (-t)) k1Impl s1 hg sl g ⟨nlImpl.1, fun _ => nlImpl.2.1 _, fun _ _ _ => nlImpl.2.2 _ _ _⟩ (fun _ => psImpl _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx ofRealMulVec
    (by rw [subringExt] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
