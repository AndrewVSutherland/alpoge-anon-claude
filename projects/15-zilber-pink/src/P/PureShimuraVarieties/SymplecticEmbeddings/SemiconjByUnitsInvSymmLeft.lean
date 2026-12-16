import P.PureShimuraVarieties.SymplecticEmbeddings.Rules

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}

theorem xEqY_40 {Y : Type} {b : ℕ} {S : Y → Prop} (h : submonoidEnd_2 b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem iffDerivationCastMatrix {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem mulIdentity_444 {a b : matrixSymplecticGroup g ℚ} (p : a ∈ subalgebraInProof_20 U ρ i) (q : b ∈ rulesImpl U ρ i) : a * b = b * a := mulIdentity_34 p q
theorem subfieldInProof_2.iMemRules (h : subfieldInProof_2 y U ρ τ i) : i ∈ rulesImpl U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : matrixSymplecticGroup g K}
theorem submoduleLeP_2 {ρ₁ ρ₂ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} : (∀ x ∈ U, φ * matrixInProof_10 K (ρ₁ x) = matrixInProof_10 K (ρ₂ x) * φ) ↔
    ∀ x ∈ submoduleInProof_103 U K, φ * matrixInProof_30 ρ₁ K x = matrixInProof_30 ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ matrixInProof_30 ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ matrixInProof_30 ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [matrixEqCast, matrixEqCast]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [matrixEqCast, matrixEqCast] at this⟩
theorem mulMembership_5 {S : Submodule K (matrixSymplecticGroup g K)} (h : ∀ x ∈ U, matrixInProof_10 K (ρ x) ∈ S) : ∀ x ∈ submoduleInProof_103 U K, matrixInProof_30 ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (matrixInProof_30 ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (matrixEqCast ρ K x)).mpr (h x m))
theorem subalgebraInProof_22.mul (p : subalgebraInProof_22 c₂ c₃ ψ) (q : subalgebraInProof_22 c₁ c₂ φ) : subalgebraInProof_22 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem subalgebraInProof_22.fderivIdentity {u : (matrixSymplecticGroup g K)ˣ} (p : subalgebraInProof_22 c₁ c₂ u.1) : subalgebraInProof_22 c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def submoduleInProof_59 : Submodule K (matrixSymplecticGroup g K) where
  carrier := {φ | subalgebraInProof_22 c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem subalgebraInProof_22.matrixInProof_10 {φ : matrixSymplecticGroup g ℚ} (p : subalgebraInProof_22 c₁ c₂ φ) : subalgebraInProof_22 c₁ c₂ (matrixInProof_10 K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (SymplecticEmbeddings.matrixInProof_10 K), fun x m => SemiconjBy.map (p.2 x m) (SymplecticEmbeddings.matrixInProof_10 K)⟩
theorem subalgebraInProof_22.aevalIdentity_2 (p : subalgebraInProof_22 c₁ c₂ φ) : φ ∈ Submodule.span K (SymplecticEmbeddings.matrixInProof_10 K '' (submoduleInProof_59 c₁ c₂ ℚ)) := iffSubmoduleSpan.2 fun f =>
  ⟨fun x m => (algebraMapEqMul_3 f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (algebraMapEqMul_2 f _ φ)),
    fun x m => (algebraMapEqMul_3 f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (algebraMapEqMul_2 f _ φ))⟩
theorem subringInProof_27.zModIff (z : subringInProof_27 U ρ τ i) : φ ∈ bAImpl K (subalgebraInProof_20 U ρ i) ↔ ∀ b ∈ rulesImpl U ρ i, φ * matrixInProof_10 K b = matrixInProof_10 K b * φ :=
  ⟨fun h b m => mulIdentity_34 h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, mulIdentity_444 p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.wMembership_10 fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem subringInProof_27.ofRealIdentity_6 (z : subringInProof_27 U ρ τ i) (h : i ∈ rulesImpl U ρ i) : φ ∈ subalgebraMatrix (bAImpl K (subalgebraInProof_20 U ρ i)) ↔
    (∀ x ∈ submoduleInProof_103 U K, φ * matrixInProof_30 ρ K x = matrixInProof_30 ρ K x * φ) ∧ ∀ b ∈ rulesImpl U ρ i, φ * matrixInProof_10 K b = matrixInProof_10 K b * φ :=
  ⟨fun p => ⟨submoduleLeP_2.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.zModIff.1 p.1⟩, fun p => ⟨z.zModIff.2 p.2, fun _ m => mulIdentity_34 m (Set.forall_mem_image.2 fun _ q => (matrixMemA
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (submoduleLeP_2.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem equivalenceGtSubalgebra : Equivalence fun c₁ c₂ : numberFieldHeight y U ρ i => ∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [subalgebraInProof_22]⟩, fun ⟨_, p⟩ => ⟨_, p.fderivIdentity⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem subalgebraInProof_22.ringHomEqSupport (z : subringInProof_27 U ρ τ i) {φ : matrixSymplecticGroup g ℚ} (p : subalgebraInProof_22 c₁ c₂ φ) : subalgebraInProof_22 c₂ c₁ (ringHomEqSupport φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((mulIdentity_222 (p.1 x m) (iffMulNegEqNegOfAddEqZeroLeft.1 (c₁.re.2.2.2.1 x m).1)
    (iffMulNegEqNegOfAddEqZeroLeft.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => mIdentity_11 b ▸ mulIdentity_222 (p.2 _ (z.cBImpl b m).2)
      (c₁.en _ (z.cBImpl b m).2).2 (c₂.en _ (z.cBImpl b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : matrixSymplecticGroup g ℚ_[l]}
theorem numberFieldHeight.matrixIdentity_1198 (c : numberFieldHeight y U ρ i) {b} (m : b ∈ rulesImpl U ρ i) : matrixInProof_10 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * matrixInProof_10 _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem numberFieldHeight.matrixIdentity_890 (c : numberFieldHeight y U ρ i) {x} (m : x ∈ submoduleInProof_103 U ℚ_[l]) :
    matrixInProof_30 c.ρ' _ x = (c.V l).1 * matrixInProof_30 ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.valuationLtOne_9 l _ (c.valuationLtOne_9 l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem subalgebraIffSubmodule : subalgebraInProof_22 c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ submoduleInProof_103 U ℚ_[l], n * matrixInProof_30 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    matrixInProof_30 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ rulesImpl U ρ i, n * matrixInProof_10 _ b = matrixInProof_10 _ b * n :=
  and_congr (submoduleLeP_2.trans (forall₂_congr fun x m => by rw [c₁.matrixIdentity_890 m, c₂.matrixIdentity_890 m, iffDerivationCastMatrix]))
    (forall₂_congr fun b m => by rw [c₁.matrixIdentity_1198 m, c₂.matrixIdentity_1198 m, iffDerivationCastMatrix])
theorem subalgebraMatrixIff (z : subringInProof_27 U ρ τ i) (h : i ∈ rulesImpl U ρ i) : subalgebraInProof_22 c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ subalgebraMatrix (bAImpl ℚ_[l] (subalgebraInProof_20 U ρ i)) :=
  (subalgebraIffSubmodule.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.valuationLtOne_9 l x m).1.1, fun p x m => p _ (c.valuationLtOne_9 l x m).1.2⟩)).trans
      (z.ofRealIdentity_6 h).symm
theorem numberFieldHeight.weightInProof (z : subringInProof_27 U ρ τ i) (c : numberFieldHeight y U ρ i) : matrixInProof_10 ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ bAImpl _ (subalgebraInProof_20 U ρ i) ∧
    (c.V l)⁻¹.1 * matrixInProof_10 ℚ_[l] c.γ.1 ∈ bAImpl _ (subalgebraInProof_20 U ρ i) :=
  ⟨z.zModIff.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.zModIff.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.matrixIdentity_1198 m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem numberFieldHeight.mvPolynomialNeAeval (c : numberFieldHeight y U ρ i) {b} (m : b ∈ rulesImpl U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => matrixIdentity_52 (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine submoduleLeP_2.2 (fun x p => ?_) x p
  rw [c.matrixIdentity_1198 m, c.matrixIdentity_890 p, iffDerivationCastMatrix]
  exact submoduleLeP_2.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.valuationLtOne_9 2 x p).1.2)
theorem subalgebraInProof_22.ofRealIdentity_6 (z : subringInProof_27 U ρ τ i) (h : i ∈ rulesImpl U ρ i) {K : Type} [Field K] [CharZero K] {d j : matrixSymplecticGroup g K} (p : subalgebraInProof_22 c c d)
    (q : ∀ b ∈ rulesImpl U ρ i, SymplecticEmbeddings.matrixInProof_10 K (c.γ.1 * b * c.γ⁻¹.1) * j = j * SymplecticEmbeddings.matrixInProof_10 K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.aevalIdentity_2
  have k := (subalgebraMatrixIff (c := c) (n := (c.V 2)⁻¹.1 * SymplecticEmbeddings.matrixInProof_10 _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using subalgebraInProof_22.matrixInProof_10 ℚ_[2] m)
  have e : SymplecticEmbeddings.matrixInProof_10 _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * SymplecticEmbeddings.matrixInProof_10 _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * SymplecticEmbeddings.matrixInProof_10 _ c.γ.1)) (k.2 _ (c.weightInProof z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change SymplecticEmbeddings.matrixInProof_10 K r * j = j * SymplecticEmbeddings.matrixInProof_10 K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    matrixIdentity_52 (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end PureShimura.SymplecticEmbeddings
