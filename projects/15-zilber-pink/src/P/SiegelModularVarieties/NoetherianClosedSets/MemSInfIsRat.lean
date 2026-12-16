import P.MumfordTateHeights.ThetaFunctions.CenterInvariant
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds.subgroupInProof_6
open Matrix Complex OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof mulMemOfReal IsRat)
variable {ι : Type} [Fintype ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ}

theorem singleIdentity_9 (s t : ℝ) : ThetaFunctions.eeImpl (s + t) = ThetaFunctions.eeImpl s * ThetaFunctions.eeImpl t := by rw [ThetaFunctions.eeImpl, ThetaFunctions.eeImpl, ThetaFunctions.eeImpl, ← exp_add]; congr 1; push_cast; ring
theorem subringIdentityIdentity_123 (x y z : ι → ℝ) : subringIdentity E (x + y) z = subringIdentity E x z + subringIdentity E y z := add_dotProduct _ _ _
theorem subringIdentityIdentity_229 (x y z : ι → ℝ) : subringIdentity E x (y + z) = subringIdentity E x y + subringIdentity E x z := by rw [subringIdentity, mulVec_add, dotProduct_add]; rfl
theorem subringIdentityIdentity_26 (h : Eᵀ = -E) (x y : ι → ℝ) : subringIdentity E x y = -subringIdentity E y x := by
  have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [transpose_apply, Matrix.neg_apply, map_apply] at this ⊢
    exact_mod_cast this
  rw [subringIdentity, subringIdentity, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem subringIdentityEqMul_3 (N : ℕ) (a b : ι → ℤ) : subringIdentity E (finrankIdentity N a) (toSubmoduleInProof b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N := by
  simp only [subringIdentity, finrankIdentity, toSubmoduleInProof, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
theorem trdegIdentity_2 (y z p : ι → ℝ) : subringInProof_7 E y θ (p + z) = ThetaFunctions.eeImpl (subringIdentity E y z / 2) * (ThetaFunctions.eeImpl (-subringIdentity E z p / 2) * subringInProof_7 E (y + z) θ p) := by
  rw [subringInProof_7, subringInProof_7, ← mul_assoc, ← mul_assoc, ← singleIdentity_9, ← singleIdentity_9, subringIdentityIdentity_123, subringIdentityIdentity_229, add_assoc p, add_comm z y]
  congr 2; ring

theorem submoduleIff_12 {W : Submodule ℝ (ι → ℝ)} : IsRat W ↔ ∀ (φ : ℝ →ₗ[ℚ] ℚ), ∀ x ∈ W, (fun i => (φ (x i) : ℝ)) ∈ W := by
  classical
  refine ⟨fun h φ x hx => ?_, fun h x hx => ?_⟩
  · have : ∀ t : ℝ, (fun i => (φ (t * x i) : ℝ)) ∈ W := by
      refine Submodule.span_induction (p := fun x _ => ∀ t : ℝ, (fun i => (φ (t * x i) : ℝ)) ∈ W) ?_ ?_ ?_ ?_ (h hx)
      · rintro _ ⟨h1, a, rfl⟩ t
        convert W.smul_mem (φ t : ℝ) h1 using 1
        funext i
        rw [toSubmoduleInProof, mul_comm, ← zsmul_eq_mul, map_zsmul]
        simp [toSubmoduleInProof, mul_comm]
      · intro t
        convert W.zero_mem using 1
        funext i; simp
      · intro y z _ _ a b t
        convert W.add_mem (a t) (b t) using 1
        funext i; simp [mul_add]
      · intro c y _ a t
        simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using a (t * c)
    simpa only [one_mul] using this 1
  · let B := Module.Basis.ofVectorSpace ℚ ℝ
    have e : x = ∑ b ∈ Finset.univ.biUnion fun i => (B.repr (x i)).support, B b • fun i => (B.coord b (x i) : ℝ) := by
      funext i
      have := B.linearCombination_repr (x i)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun i => (B.repr (x i)).support) (Finset.mem_univ i)) (fun b a => a • B b) fun _ _ => zero_smul _ _] at this
      rw [Finset.sum_apply]
      exact this.symm.trans (Finset.sum_congr rfl fun b _ => by rw [Rat.smul_def, mul_comm]; rfl)
    refine e ▸ sum_mem fun b _ => Submodule.smul_mem _ _ ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => B.coord b (x i)
    choose a ha using hd
    have d0 : ((d : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
    refine (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨W.smul_mem _ (h _ x hx), a, funext fun i => ?_⟩)
    have := congrArg (Rat.cast : ℚ → ℝ) (ha i)
    simpa [toSubmoduleInProof] using this.symm

variable [DecidableEq ι] {J : Matrix ι ι ℝ}
theorem fIdentity_36 (T : intermediateFieldInProof E J θ) (a : ι → ℤ) (y : ι → ℝ) : subringInProof_7 E y θ (toSubmoduleInProof a + toSubmoduleInProof a) = ThetaFunctions.eeImpl (2 * subringIdentity E y (toSubmoduleInProof a)) * θ y := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ p, ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof a) p / 2) * θ (p + toSubmoduleInProof a) = ε * θ p := by
    rcases T.mapsToIdentity a with h | h
    · exact ⟨1, one_mul _, fun p => (congrFun h p).trans (one_mul _).symm⟩
    · exact ⟨-1, by simp, fun p => (congrFun h p).trans (by simp)⟩
  have z : subringIdentity E (toSubmoduleInProof a) (toSubmoduleInProof a) = 0 := by linarith [subringIdentityIdentity_26 T.mNePolynomial.equivPerm_3 (toSubmoduleInProof a) (toSubmoduleInProof a)]
  have a1 := e2 (y + toSubmoduleInProof a)
  rw [subringIdentityIdentity_229, z, add_zero] at a1
  have a2 : θ y = ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof a) y / 2) * (ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof a) y / 2) * θ (y + toSubmoduleInProof a + toSubmoduleInProof a)) := by
    rw [a1, mul_left_comm, e2, ← mul_assoc, e1, one_mul]
  rw [a2, subringInProof_7, ← mul_assoc, ← mul_assoc, ← singleIdentity_9, ← singleIdentity_9, subringIdentityIdentity_229, subringIdentityIdentity_26 T.mNePolynomial.equivPerm_3 (toSubmoduleInProof a) y, add_comm _ y, add_assoc y]
  congr 2; ring
theorem monicEqAlgebraMap (h : IsUnit E.det) {W : Submodule ℝ (ι → ℝ)} (r : IsRat W) (n : W ≠ ⊥) :
    ∃ μ l : ι → ℤ, toSubmoduleInProof l ∈ W ∧ μ ⬝ᵥ E *ᵥ l = 1 := by
  obtain ⟨a, h1, h2⟩ : ∃ a : ι → ℤ, toSubmoduleInProof a ∈ W ∧ a ≠ 0 := by
    by_contra c
    refine n (le_bot_iff.1 (r.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨h1, a, rfl⟩
    rw [show a = 0 from not_not.1 fun e => c ⟨a, h1, e⟩]
    exact funext fun _ => Int.cast_zero
  obtain ⟨μ, hμ⟩ := Finset.gcd_eq_sum_mul Finset.univ (E *ᵥ a)
  choose t ht using fun i => Finset.gcd_dvd (f := E *ᵥ a) (Finset.mem_univ i)
  generalize Finset.univ.gcd (E *ᵥ a) = d at hμ ht
  have e : a = d • E⁻¹ *ᵥ t := by
    rw [← mulVec_smul, ← show E *ᵥ a = d • t from funext ht, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  have d0 : d ≠ 0 := fun z => h2 (by rw [e, z, zero_smul])
  refine ⟨μ, E⁻¹ *ᵥ t, (W.smul_mem_iff (Int.cast_ne_zero.2 d0 : (d : ℝ) ≠ 0)).1 ?_, mul_left_cancel₀ d0 ?_⟩
  · convert h1 using 1
    funext i; rw [e]; simp [toSubmoduleInProof]
  · rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← e, mul_one, dotProduct_comm]
    exact hμ.symm

theorem q3Impl : MatrixIntermediateFieldCondition_4 := by
  intro ι _ _ E J θ T
  refine ⟨fun N σ u w c _ h q l => ⟨fun j => ?_, h.2⟩, fun nz W L r n => ?_, fun w => ⟨sInf (ThetaFunctions.submoduleInProof_80 J w),
    ⟨submoduleIff_12.2 fun φ x hx => Submodule.mem_sInf.2 fun W hW => submoduleIff_12.1 hW.1 φ x (Submodule.mem_sInf.1 hx W hW),
      fun x hx => Submodule.mem_sInf.2 fun W hW => hW.2.1 x (Submodule.mem_sInf.1 hx W hW),
      Submodule.mem_sInf.2 fun W hW => hW.2.2⟩, fun W hW => sInf_le hW⟩⟩
  · obtain ⟨s, hs⟩ := h.1 (j * q)
    have fa : ∀ x y : ι → ℤ, finrankIdentity N x + finrankIdentity N y = finrankIdentity N (x + y) := fun x y => funext fun i => by simp [finrankIdentity, add_div]
    have e1 : ((j : ℝ) / N) • ((q : ℝ) • w + toSubmoduleInProof l) = (((j * q : ℤ) : ℝ) / N) • w + finrankIdentity N (j • l) := funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toSubmoduleInProof, finrankIdentity, Int.cast_mul]; ring
    have e2 : ((j : ℝ) / N) • ((q : ℝ) • w + toSubmoduleInProof l + toSubmoduleInProof (q • c + (u *ᵥ l - l))) =
        (((j * q : ℤ) : ℝ) / N) • (w + toSubmoduleInProof c) + finrankIdentity N (u *ᵥ (j • l)) := funext fun i => by
      simp only [mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toSubmoduleInProof, finrankIdentity, Int.cast_mul, Int.cast_add,
        Int.cast_sub]; ring
    rw [e1, e2]
    have n0 : ThetaFunctions.eeImpl (-subringIdentity E (finrankIdentity N (u *ᵥ (j • l))) ((((j * q : ℤ) : ℝ) / N) • (w + toSubmoduleInProof c)) / 2) ≠ 0 := exp_ne_zero _
    refine ⟨σ (ThetaFunctions.eeImpl (-subringIdentity E (finrankIdentity N (j • l)) ((((j * q : ℤ) : ℝ) / N) • w) / 2)) * s /
      ThetaFunctions.eeImpl (-subringIdentity E (finrankIdentity N (u *ᵥ (j • l))) ((((j * q : ℤ) : ℝ) / N) • (w + toSubmoduleInProof c)) / 2), fun a => ?_⟩
    have colIdentity : ∀ t : ℝ, eeImpl ((t : ℂ) / 2) = ThetaFunctions.eeImpl (t / 2) := fun t => by unfold eeImpl ThetaFunctions.eeImpl; push_cast; ring_nf
    have h2 := h.2 a (j • l)
    rw [colIdentity, colIdentity] at h2
    rw [trdegIdentity_2, trdegIdentity_2 (finrankIdentity N (u *ᵥ a)), map_mul, map_mul, h2, fa, fa, hs, ← mulVec_add, mul_left_comm (_ / _),
      ← mul_assoc (_ / _), div_mul_cancel₀ _ n0, mul_assoc]
  · obtain ⟨μ, l, h1, h2⟩ := monicEqAlgebraMap T.mNePolynomial.aevalIdentity r n
    choose c hc using fun i : Fin L => nz (finrankIdentity (2 * L) (((i : ℕ) : ℤ) • μ))
    refine ⟨fun i => ((i : ℕ) : ℤ) • μ + (L : ℤ) • fun a => ((c i a : ℕ) : ℤ), fun ξ h => funext fun i => ?_⟩
    have hLNonneg : L ≠ 0 := i.pos.ne'
    have L1 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hLNonneg
    have L2 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hLNonneg
    have eyImpl : ∀ i : Fin L, finrankIdentity (2 * L) (((i : ℕ) : ℤ) • μ + (L : ℤ) • fun a => ((c i a : ℕ) : ℤ)) =
        finrankIdentity (2 * L) (((i : ℕ) : ℤ) • μ) + mulMemOfReal (c i) := fun i => funext fun a => by
      simp only [finrankIdentity, mulMemOfReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
    have := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i : Fin L => exp (2 * Real.pi * I / L) ^ (i : ℕ))
      (v := fun i => ξ i * θ (finrankIdentity (2 * L) (((i : ℕ) : ℤ) • μ) + mulMemOfReal (c i)))
      (fun a b e => Fin.ext ((isPrimitiveRoot_exp L hLNonneg).pow_inj a.2 b.2 e)) fun k => by
        have m : toSubmoduleInProof (((k : ℕ) : ℤ) • l) ∈ W := by
          convert W.smul_mem (k : ℕ) h1 using 1
          funext a; simp [toSubmoduleInProof]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans (h _ (W.add_mem m m))
        beta_reduce
        rw [fIdentity_36 T, subringIdentityEqMul_3, eyImpl, mul_assoc, mul_comm (θ _), mulVec_smul, dotProduct_smul, add_dotProduct, smul_dotProduct,
          smul_dotProduct, h2, ← pow_mul, ← exp_nat_mul, ThetaFunctions.eeImpl]
        congr 2
        generalize (fun a => ((c j a : ℕ) : ℤ)) ⬝ᵥ E *ᵥ l = z
        refine exp_eq_exp_iff_exists_int.2 ⟨-(((k : ℕ) : ℤ) * z), ?_⟩
        simp only [smul_eq_mul]; push_cast; field_simp; ring
    exact (mul_eq_zero.1 (congrFun this i)).resolve_right (hc i)

end OptimalSubvarieties.ThetaValueBounds.subgroupInProof_6
