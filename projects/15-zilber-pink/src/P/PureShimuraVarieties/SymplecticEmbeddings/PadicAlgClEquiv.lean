import P.PureShimuraVarieties.SymplecticEmbeddings.SemiconjByUnitsInvSymmLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}

theorem subgroupEquiv_2 (relativeInequalityAtMono : IsOfFinOrderExpCondition) (h : subfieldInProof_2 y U ρ τ i) (z : subringInProof_27 U ρ τ i) (c : numberFieldHeight y U ρ i) : ∃ α : subalgebraInProof_20 U ρ i ≃ₐ[ℚ] subalgebraInProof_20 U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, a4Impl⟩ := (relativeInequalityAtMono D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.mvPolynomialNeAeval (subfieldInProof_2.iMemRules h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (matrixInProof_387 _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (subalgebraInProof_20 U ρ i).val.toLinearMap) a1
    fun a b => a4Impl _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ subalgebraInProof_20 U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (subalgebraInProof_20 U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ subalgebraInProof_20 U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ subalgebraInProof_20 U ρ i
      refine d.supportEqUpdate fun b q => (iffDerivationCastMatrix c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.mvPolynomialNeAeval (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (matrixInProof_10 (ι := idealMvPowerSeries_2 g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (bAImpl ℚ_[2] a.range).comap (matrixInProof_387 _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      matrixMemA (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.zModIff.1 (c.weightInProof z).1 _ (subfieldInProof_2.iMemRules h)).symm⟩
        have p := c.valuationLtOne_9 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := mulMembership_5 (ρ := c.ρ') (K := ℚ_[2]) (S := (bAImpl ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (matrixInProof_10 ℚ_[2] c.γ⁻¹.1, matrixInProof_10 ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show matrixInProof_10 ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = matrixInProof_10 _ c.γ⁻¹.1 * matrixInProof_10 ℚ_[2] (c.ρ' x) * matrixInProof_10 _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, matrixEqCast] at this
        exact (congrArg (· ∈ bAImpl ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.weightInProof z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.weightInProof z).1)
    replace this : W.1 * (W⁻¹.1 * matrixInProof_10 _ x.1 * W.1) * W⁻¹.1 ∈ bAImpl ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (iffSubmoduleSpan.1 ((toSubmoduleEqSubmodule_2 _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem subfieldSubring_3 (relativeInequalityAtMono : IsOfFinOrderExpCondition) : ValuationSubringPrimeCondition_7 fun {_ g} y U ρ τ i c => subfieldInProof_2 y U ρ τ i → subringInProof_27 U ρ τ i → ∃ f : numberFieldHeight y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using subgroupEquiv_2 relativeInequalityAtMono h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((subalgebraInProof_20 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (subalgebraInProof_20 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : subalgebraInProof_20 U ρ i}, x ∈ Subalgebra.center ℚ (subalgebraInProof_20 U ρ i) ↔ ∀ a ∈ subalgebraInProof_20 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := xEqY_40 (submonoidEndCard fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => injectiveInProof_29 (T := fun x : subalgebraInProof_20 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (aevalIdentity_13 (S := (fun x => matrixInProof_10 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (idealMvPowerSeries_2 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (matrixInProof_10 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff matrixIdentity_52] at n
        exact congrArg _ (sub_eq_zero.1 (d.mulEqZero (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((matrixInProof_10 ℂ).toRatAlgHom.comp (subalgebraInProof_20 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => matrixInProof_10 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (matrixIdentity_52 e))
  have mem := fun c (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (subalgebraInProof_20 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (subalgebraInProof_20 U ρ i).toSubmodule)
    ((subalgebraInProof_20 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : subalgebraInProof_20 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, n2Impl⟩ := d.isUnitEqMul F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (iffDerivationCastMatrix _ _ _ _ _).2 (mulIdentity_444 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (iffDerivationCastMatrix _ _ _ _ _).2 ((n2Impl _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem padicAlgClEquiv (l1 : SiegelModularVarieties.coefficientNormImpl) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) (relativeInequalityAtMono : IsOfFinOrderExpCondition) : ContainsSpecialLinearCardCondition_2 := fun D g => by
  classical
  obtain ⟨a, h1⟩ := subfieldSubring_3 relativeInequalityAtMono D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1)) (R := fun c₁ c₂ : numberFieldHeight y U ρ i => ∀ φ, subalgebraInProof_22 c₁ c₂ φ →
      matrixInProof_10 ℝ φ * ofRealIdentity c₁.τ = ofRealIdentity c₂.τ * matrixInProof_10 ℝ φ) equivalenceGtSubalgebra fun o => by
    let T := fun j : matrixSymplecticGroup g ℝ => j * j = -1 ∧ subalgebraInProof_22 o o (j - ofRealIdentity o.τ) ∧
      ∀ b ∈ rulesImpl U ρ i, matrixInProof_10 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * matrixInProof_10 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using subalgebraInProof_22.ofRealIdentity_6 z (subfieldInProof_2.iMemRules h) ((submoduleInProof_59 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := xEqY_40 (injectiveInProof_29 (T := T) (aevalIdentity_13 (S := matrixInProof_178 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) matrixInProof_178) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff injectiveMatrix_17] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) matrixInProof_178 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => injectiveMatrix_17 e)
    choose! u hu using fun c (p : ∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 o c φ.1) => show ∃ u : (matrixSymplecticGroup g ℝ)ˣ, subalgebraInProof_22 o c u.1 from
      p.elim fun φ p => ⟨Units.map (matrixInProof_10 (ι := idealMvPowerSeries_2 g) ℝ).toMonoidHom φ, p.matrixInProof_10 ℝ⟩
    have t : ∀ c, (∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 o c φ.1) → T ((u c)⁻¹.1 * ofRealIdentity c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).fderivIdentity.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨submoduleLeP_2.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (ofRealIdentity _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := submoduleLeP_2.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (tendstoGtAtTop _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.wMembership c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (tendstoGtAtTop _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (matrixInProof_30 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * ofRealIdentity c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := subalgebraInProof_22.ofRealIdentity_6 z (subfieldInProof_2.iMemRules h) (((hu _ q).fderivIdentity.mul (s.matrixInProof_10 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (iffDerivationCastMatrix (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end PureShimura.SymplecticEmbeddings
