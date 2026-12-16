import P.PureShimuraVarieties.SymplecticEmbeddings.AevalIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex
open scoped ComplexOrder
variable {V ι : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

theorem reprIdentity_4 (B : LinearMap.BilinForm ℝ V) (s : ∀ x y, B x y = B y x) (p : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ (k : ℕ) (b : Module.Basis (Fin k) ℝ V), ∀ x i, b.repr x i = B x (b i) := by
  obtain ⟨v, o⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨s⟩
  have d := fun i => Real.sqrt_pos.2 (p _ (v.ne_zero i))
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis _ ℝ V, ∀ i, b i = (√(B (v i) (v i)))⁻¹ • v i :=
    ⟨v.unitsSMul fun i => Units.mk0 _ (inv_ne_zero (d i).ne'), fun i => Module.Basis.unitsSMul_apply i⟩
  refine ⟨_, b, fun x i => LinearMap.congr_fun (f := b.coord i) (g := LinearMap.flip B (b i)) (b.ext fun j => ?_) x⟩
  change b.repr (b j) i = B (b j) (b i)
  rw [b.repr_self, Finsupp.single_apply, hb, hb, map_smul, map_smul, LinearMap.smul_apply]
  split_ifs with h
  · rw [h, smul_smul, ← mul_inv, Real.mul_self_sqrt (p _ (v.ne_zero i)).le, smul_eq_mul,
      inv_mul_cancel₀ (p _ (v.ne_zero i)).ne']
  · rw [show B (v j) (v i) = 0 from o h, smul_zero, smul_zero]
abbrev matrixInProof_178 : Matrix ι ι ℝ →ₐ[ℝ] Matrix ι ι ℂ := ofRealAm.mapMatrix
theorem injectiveMatrix_17 : Function.Injective (matrixInProof_178 (ι := ι)) := Matrix.map_injective ofReal_injective
theorem matrixIdentity_264 (A : Matrix ι ι ℝ) : (matrixInProof_178 A)ᴴ = matrixInProof_178 Aᵀ := by ext i j; exact conj_ofReal _
theorem posDefInProof_16 {H : Matrix ι ι ℂ} (h : H.PosDef) : (H.map re).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => (congrArg re (h.1.apply i j) :)) fun x n => ?_
  have := (pos_iff.1 (h.dotProduct_mulVec_pos (x := fun i => (x i : ℂ)) fun z => n (funext fun i =>
    ofReal_eq_zero.1 (congrFun z i)))).1
  simpa [dotProduct, mulVec] using this

theorem posDefEqMul (w : BinaryPolynomialImpl.LieAlgebraIsKillingCondition) (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (θ : V →ₗ[ℝ] V) (κ : LinearMap.BilinForm ℝ V) (r : V →ₗ[ℝ] Matrix ι ι ℝ)
    (al : ∀ x y, β x y = -β y x) (tt : ∀ x, θ (θ x) = x) (tb : ∀ x y, θ (β x y) = β (θ x) (θ y))
    (flipCondition : ∀ x y, κ x y = κ y x) (toSubringInProof : ∀ x y z, κ (β x y) z = κ (β z x) y) (kt : ∀ x y, κ x (θ y) = κ (θ x) y)
    (mvPolynomialIff : ∀ x, x ≠ 0 → κ x (θ x) < 0) (pf : ∀ z, (∀ x y, κ (β x y) z = 0) → z = 0) (relIndexNeZero : Function.Injective r)
    (normLeC : ∀ x y, r (β x y) = r x * r y - r y * r x) {v₀ : ι → ℂ}
    (injectiveIdentity : ∀ v, ∃ a ∈ Algebra.adjoin ℂ (Set.range fun x => matrixInProof_178 (r x)), a *ᵥ v₀ = v)
    (sp : ∀ a ∈ Algebra.adjoin ℂ (Set.range fun x => matrixInProof_178 (r x)), a *ᵥ v₀ = 0 → a = 0) :
    ∃ H : Matrix ι ι ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (θ x)) := by
  obtain ⟨k, b, hb⟩ := reprIdentity_4 (-κ.compl₂ θ) (fun x y => by simp [kt x, flipCondition y]) fun x n => by simpa using mvPolynomialIff x n
  replace hb : ∀ x i, b.repr x i = -κ x (θ (b i)) := hb
  obtain ⟨γ, hγ⟩ : ∃ γ : V →ₗ[ℝ] V →ₗ[ℝ] V, ∀ x y, γ x y = β x y + β (θ x) y + β x (θ y) - β (θ x) (θ y) :=
    ⟨β + β ∘ₗ θ + β.compl₂ θ - (β ∘ₗ θ).compl₂ θ, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : V →ₗ[ℝ] Matrix ι ι ℂ, ∀ x, X x = (1 + I) • matrixInProof_178 (r x) + (1 - I) • matrixInProof_178 (r (θ x)) :=
    ⟨(1 + I) • matrixInProof_178.toLinearMap ∘ₗ r + (1 - I) • matrixInProof_178.toLinearMap ∘ₗ r ∘ₗ θ, fun _ => rfl⟩
  have submoduleInProof_41 : ∀ x y, X x * X y - X y * X x = X (γ x y) := fun x y => by
    simp only [hX, hγ, map_add, map_sub, map_mul, tb, tt, normLeC, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> first | linear_combination I_mul_I | linear_combination -I_mul_I
  have ofRealMulVec : ∀ x, matrixInProof_178 (r x) = (4 : ℂ)⁻¹ • ((1 - I) • X x + (1 + I) • X (θ x)) := fun x => by
    simp only [hX, tt]
    match_scalars <;> first | linear_combination (2 : ℂ)⁻¹ * I_mul_I | linear_combination -(2 : ℂ)⁻¹ * I_mul_I
  have xs : ∀ x, X x = ∑ i, b.repr x i • X (b i) := fun x => by simp only [← map_smul, ← map_sum, b.sum_repr]
  have e : Algebra.adjoin ℂ (Set.range fun x => matrixInProof_178 (r x)) = (FreeAlgebra.lift ℂ fun i => X (b i)).range := by
    rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift]
    have g1 : ∀ i, X (b i) ∈ Algebra.adjoin ℂ (Set.range fun i => X (b i)) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have g2 : ∀ x, matrixInProof_178 (r x) ∈ Algebra.adjoin ℂ (Set.range fun x => matrixInProof_178 (r x)) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have : ∀ x, X x ∈ Algebra.adjoin ℂ (Set.range fun i => X (b i)) := fun x => by
      rw [xs]; exact sum_mem fun i _ => Subalgebra.smul_mem _ (g1 i) (b.repr x i : ℂ)
    refine le_antisymm (Algebra.adjoin_le (Set.range_subset_iff.2 fun x => ?_))
      (Algebra.adjoin_le (Set.range_subset_iff.2 fun x => ?_))
    · rw [ofRealMulVec]; exact Subalgebra.smul_mem _ (add_mem (Subalgebra.smul_mem _ (this _) _) (Subalgebra.smul_mem _ (this _) _)) _
    · rw [hX]; exact add_mem (Subalgebra.smul_mem _ (g2 _) _) (Subalgebra.smul_mem _ (g2 _) _)
  rw [e] at injectiveIdentity sp
  have li : ∀ a : Fin k → ℝ, ∑ i, a i • b i = 0 → ∀ i, a i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent
  have pr : ∀ a : Fin k → ℝ, (∀ i j, ∑ l, b.repr (γ (b i) (b j)) l * a l = 0) → ∀ i, a i = 0 := fun a h => li a (by
    have z : γ.compr₂ (κ.flip (θ (∑ l, a l • b l))) = 0 := b.ext fun i => b.ext fun j => by
      simpa [hb, mul_comm] using h i j
    replace z : ∀ x y, κ (γ x y) (θ (∑ l, a l • b l)) = 0 := LinearMap.congr_fun₂ z
    refine (tt _).symm.trans ((congrArg θ (pf _ fun x y => ?_)).trans θ.map_zero)
    have z1Impl := z x y
    have z2Impl := z (θ x) y
    have powMemAddSubmonoid := z x (θ y)
    have finCasesExacts := z (θ x) (θ y)
    simp only [hγ, tt, map_add κ, map_sub κ, LinearMap.add_apply, LinearMap.sub_apply] at z1Impl z2Impl powMemAddSubmonoid finCasesExacts
    linarith)
  obtain ⟨H, p, h⟩ := aevalIdentity (c := fun i j l => b.repr (γ (b i) (b j)) l) (X₀ := fun i => X (b i)) (fun i j l => by
      have := toSubringInProof (b i) (θ (b j)) (b l)
      have := toSubringInProof (θ (b i)) (b j) (b l)
      have := toSubringInProof (b i) (b j) (b l)
      have := toSubringInProof (b i) (b j) (θ (b l))
      have := kt (β (θ (b l)) (b i)) (b j)
      have := kt (β (b l) (θ (b i))) (b j)
      have := kt (β (θ (b l)) (θ (b i))) (b j)
      have := kt (β (θ (b i)) (b j)) (b l)
      have := kt (β (b i) (θ (b j))) (b l)
      have := kt (β (θ (b i)) (θ (b j))) (b l)
      simp only [tb, tt] at *
      simp only [hb, hγ, map_add κ, map_sub κ, LinearMap.add_apply, LinearMap.sub_apply]
      linarith)
    (fun i j l => by
      rw [← Finsupp.neg_apply, ← map_neg, hγ, hγ, al (b i), al (b i), al (θ (b i)), al (θ (b i))]
      congr 2; abel)
    (fun a h => funext fun i => Complex.ext (pr (fun l => (a l).re) (fun i j => by simpa using congrArg re (h i j)) i)
      (pr (fun l => (a l).im) (fun i j => by simpa using congrArg im (h i j)) i))
    (fun i j => by rw [submoduleInProof_41, xs]) w (Fintype.linearIndependent_iff.2 fun a h => by
      have h1 : X (∑ i, (a i).re • b i) + I • X (∑ i, (a i).im • b i) = 0 := by
        rw [← h, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, ← coe_smul, ← coe_smul, smul_smul, ← add_smul, mul_comm, re_add_im]
      have l1 := li fun i => (a i).re
      have l2Impl := li fun i => (a i).im
      generalize ∑ i, (a i).re • b i = u, ∑ i, (a i).im • b i = v at h1 l1 l2Impl
      have h2 : u + θ v = 0 ∧ θ u - v = 0 := by
        constructor <;> refine relIndexNeZero (Matrix.ext fun s t => ?_) <;>
          have := Complex.ext_iff.1 (congrFun (congrFun h1 s) t) <;> simp [hX] at this ⊢ <;> linarith [this.1, this.2]
      have h3 : u = 0 := by
        have := h2.1
        rwa [← sub_eq_zero.1 h2.2, tt, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
      exact fun i => Complex.ext (l1 h3 i) (l2Impl (by simpa [h3] using h2.2) i))
    (fun v => by obtain ⟨_, ⟨q, rfl⟩, a⟩ := injectiveIdentity v; exact ⟨q, a⟩) fun q => sp _ ⟨q, rfl⟩
  have h' : ∀ x, (X x)ᴴ * H = -(H * X x) := fun x => by
    rw [xs]
    simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, h, smul_neg, Finset.sum_neg_distrib]
  refine ⟨H.map re, posDefInProof_16 p, fun x => ?_⟩
  have : matrixInProof_178 (r x)ᵀ * H = -(H * matrixInProof_178 (r (θ x))) := by
    rw [← matrixIdentity_264, ofRealMulVec, ofRealMulVec (θ x), tt]
    simp only [conjTranspose_smul, conjTranspose_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h', star_sub, star_add,
      star_one, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
    module
  ext s t
  simpa [mul_apply] using congrArg re (congrFun (congrFun this s) t)

end PureShimura.SymplecticEmbeddings
