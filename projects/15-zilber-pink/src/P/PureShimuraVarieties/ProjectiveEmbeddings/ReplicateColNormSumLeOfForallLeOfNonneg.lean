import P.PureShimuraVarieties.AdicGaloisImages.IsComplCast
import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.ProjectiveEmbeddings.NumberFieldHeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages
open Matrix Filter Topology PureShimura.L PureShimura.AdelicGaloisAction
open SiegelModularVarieties (IdealIndRenameBindData)
variable {n m k : ℕ} {L : LieLattice n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem algebraMapIdentity_2 (f : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity (f : R →+* S) (A : PrimrecConstCondition m n R) (x : MatrixMvPolynomialCondition n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem linearMapCongrFun_2 {g : FlipCondition n R} (h : ∀ a : MatrixMvPolynomialCondition n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : MvPolynomialIsHomogeneousCondition L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (matrixInProof_14 L R)) (g := (LinearMap.mulRight R g).comp ((matrixInProof_14 L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : MatrixMvPolynomialCondition n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem mapMatrixInProof (f : R →+* S) {g : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map f) := linearMapCongrFun_2 fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem aevalInProof_4 (f : R →+* S) (i : Function.Injective f) {g : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L (g.map f)) : MvPolynomialIsHomogeneousCondition L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity] using h (f ∘ x))
end

theorem mulIdentity_7 (A : PrimrecConstCondition m n ℤ) (B : PrimrecConstCondition n k ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem mulIdentity_4 (A : PrimrecConstCondition m n ℚ) (B : PrimrecConstCondition n k ℚ) : matrixInProof_4 (A * B) = matrixInProof_4 A * matrixInProof_4 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem isUnitIdentity {α : FlipCondition n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem subtypeSubring (lv : F.CanonicalHeightsImpl) : CastMatrixCondition_2 := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := aevalInProof_4 (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : memPts D.n, MvPolynomialIsHomogeneousCondition D.L γ.1 → ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X → arithmeticAction γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (mapMatrixInProof (Int.castRingHom ℝ) a).pts (idealIdentityIdentity γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : arithmeticAction γ y ∈ D.X := TorCondition.matrixEqArithmeticAction γ ▸ v
  exact ⟨γ, mvPolynomialInProof_2.subMembershipMembership lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.fderivIdentity γ.mul_inv) _ v ((arithmeticActionIdentity_2 γ y).symm ▸ u) ⟨x, t, rfl⟩,
    arithmeticActionIdentity_2 γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : PrimrecConstCondition m n ℚ_[ℓ]}
abbrev isHomogeneousDvdCastRingHom (ℓ : ℕ) [Fact ℓ.Prime] (A : PrimrecConstCondition m n ℤ) : PrimrecConstCondition m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem expLeY : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem mvPolynomialPolynomial (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem Dv.mono (h : Dv ℓ a g) (l : b ≤ a) : Dv ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ expLeY.le (neg_le_neg l))
theorem Dv.add (h : Dv ℓ a g) (h' : Dv ℓ a g') : Dv ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem Dv.existsCharZeroIsAlgClosed (h : Dv ℓ a g) : Dv ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem Dv.mprInProof {ι : Type} {s : Finset ι} {f : ι → PrimrecConstCondition m n ℚ_[ℓ]} (h : ∀ x ∈ s, Dv ℓ a (f x)) : Dv ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => Dv.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem Dv.mul {w : PrimrecConstCondition n k ℚ_[ℓ]} (h : Dv ℓ a g) (h' : Dv ℓ b w) : Dv ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans expLeY).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem Dv.smul (h : Dv ℓ a g) (b : ℤ) : Dv ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans expLeY).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem padicNormIntLeOne (A : PrimrecConstCondition m n ℤ) : Dv ℓ 0 (isHomogeneousDvdCastRingHom ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem subringMonomialMembership {A B : PrimrecConstCondition m n ℤ} {j : ℕ} : expSym (ℓ ^ j) A B ↔ Dv ℓ j (isHomogeneousDvdCastRingHom ℓ A - isHomogeneousDvdCastRingHom ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem Dv.inlIdentity {c : ℤ} {g : PrimrecConstCondition m n ℚ_[ℓ]} (h : Dv ℓ c g) (x : MatrixMvPolynomialCondition n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem castHomIdentity_6 {A : PrimrecConstCondition m n ℤ} {α : PrimrecConstCondition m n ℚ} {e : ℕ} (h : isAlgebraicIff A = (ℓ ^ e : ℚ) • α) :
    isHomogeneousDvdCastRingHom ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem aMemIntermediateField : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (expLeY (ℓ := ℓ))).inv_tendsto_atTop
theorem tendstoAtTop_23 {x : ℕ → PrimrecConstCondition m n ℚ_[ℓ]} (h : ∀ j : ℕ, Dv ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) aMemIntermediateField
theorem atTopInProof_21 (g : PrimrecConstCondition m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, Dv ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (expLeY (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → FlipCondition n ℤ} {h h' : FlipCondition n ℚ_[ℓ]}
theorem subfieldTendsto (t : subfieldInProof_3 ℓ u h) (j : ℕ) : Dv ℓ j (h - isHomogeneousDvdCastRingHom ℓ (u (ℓ ^ j))) := t j
theorem tendstoGtAtTop_109 (t : subfieldInProof_3 ℓ u h) : Tendsto (fun j => isHomogeneousDvdCastRingHom ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (tendstoAtTop_23 (subfieldTendsto t)).const_sub h
theorem tendstoGtMatrix_16 (c : ExpSymMatrixCondition u) : ∃! h, subfieldInProof_3 ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → Dv ℓ j (isHomogeneousDvdCastRingHom ℓ (u (ℓ ^ j')) - isHomogeneousDvdCastRingHom ℓ (u (ℓ ^ j))) := fun j j' l =>
    subringMonomialMembership.1 (isSymmInProof (c _ _ (mvPolynomialPolynomial j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) aMemIntermediateField)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (tendstoGtAtTop_109 a) (tendstoGtAtTop_109 b)
theorem oneIdentity_30 : isHomogeneousDvdCastRingHom ℓ (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem subfieldTendstoSubAddCancel (t : subfieldInProof_3 ℓ u h) : Dv ℓ 0 h := by
  have := (subfieldTendsto t 0).add (padicNormIntLeOne (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem subfieldTendstoSubAddSubCancel (t : subfieldInProof_3 ℓ u h) {j : ℕ} (c : expSym (ℓ ^ j) (u (ℓ ^ j)) 1) : Dv ℓ j (h - 1) := by
  have := (subfieldTendsto t j).add (subringMonomialMembership.1 c)
  rwa [sub_add_sub_cancel, oneIdentity_30] at this
theorem subfieldGtMul (t : subfieldInProof_3 ℓ u h) (t' : subfieldInProof_3 ℓ u' h') : subfieldInProof_3 ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((subfieldTendsto t' j).mul (subfieldTendstoSubAddCancel t)).mono (add_zero _).ge).add (((padicNormIntLeOne (u' (ℓ ^ j))).mul (subfieldTendsto t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem limsupENNRealIdentity {v : ℕ → FlipCondition m ℤ} {w : FlipCondition m ℚ_[ℓ]} {A B : PrimrecConstCondition m n ℤ} (t : subfieldInProof_3 ℓ u h) (t' : subfieldInProof_3 ℓ v w)
    (c : ∀ N, 0 < N → expSym N (v N * A) (B * u N)) : w * isHomogeneousDvdCastRingHom ℓ A = isHomogeneousDvdCastRingHom ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : FlipCondition m ℚ_[ℓ] × FlipCondition n ℚ_[ℓ] => q.1 * isHomogeneousDvdCastRingHom ℓ A - isHomogeneousDvdCastRingHom ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((tendstoGtAtTop_109 t').prodMk_nhds (tendstoGtAtTop_109 t)))) (tendstoAtTop_23 fun j => by
      have := subringMonomialMembership.1 (c _ (mvPolynomialPolynomial (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem subfieldInProof_114 (c : ∀ N, 0 < N → expSym N (u N) 1) : subfieldInProof_3 ℓ u 1 := fun j => by
  have := subringMonomialMembership.1 (isSymmInProof (c _ (mvPolynomialPolynomial (ℓ := ℓ) j)))
  rw [oneIdentity_30] at this
  exact this

theorem neIffReplaceGt {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : IdealIndRenameBindData x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem mulMembership (lv : F.CanonicalHeightsImpl) (matrixInProof_26 : CoreConditionSpanInsertCondition) (S : EvenAevalIdentityValuationData) : AddSubgroupMatrixCondition S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.SrcTgtCoreConditionToRData σ y y u → ExpSymMatrixCondition u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨tendstoGtMatrix_16 (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.matrixZMod ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (TorCondition.arithmeticActionEqEval y).symm, fun _ _ => expSym_3⟩, subfieldInProof_114 fun _ _ => expSym_3⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (subtypeSubring lv D).2 γ c y m d.symm
    have t1 := expSym_5 (e N q) (expSym_3 (A := u N))
    have t2 := expSym_5 (expSym_3 (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact expSym_2 (isSymmInProof t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (ProjectiveEmbedding.mulNeZeroSmulSmul (neIffReplaceGt (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((matrixEqZero_4 D (linExpSym C) _ _ _ _ c).2.2.1 _ (inv_mem (subMembershipLePow (dvd_mul_right 3 M) i))).1
    rw [arithmeticActionIdentity_2] at e
    exact ⟨_, e, expSym_2 (co e _ _ q' (dvd_mul_left M 3)) (expSym_4 (dvd_mul_left M 3)
      (by simpa using expSym_5 (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, subfieldGtMul c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := tendstoGtMatrix_16 (ℓ := ℓ) (co d)
    have o := (tendstoGtMatrix_16 ((co d).mul (co b))).unique (subfieldGtMul c f) (subfieldInProof_114 e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, linearMapCongrFun_2 fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : FlipCondition D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (tendstoGtAtTop_109 c)) (tendstoAtTop_23 fun j => by
          have := subringMonomialMembership.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (mvPolynomialPolynomial (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity] at this
          exact this))⟩, subfieldTendstoSubAddCancel c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, tendstoGtAtTop, j, -⟩ := existsElimInl x x
    have := limsupENNRealIdentity (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (subfieldInProof_114 (u := fun _ => 1) fun _ _ => expSym_3) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine matrixInProof_26 D C σ y u b A ?_ N k q
      rw [j, show isAdicCompleteIdeal ((r : ℚ) • x) = (r : ℝ) • isAdicCompleteIdeal x from funext fun _ => by simp [isAdicCompleteIdeal], mulVec_smul, show _ *ᵥ isAdicCompleteIdeal x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [zeroLocusGt] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 tendstoGtAtTop.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end PureShimura.AdicGaloisImages
