import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.CenterInvariant2

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.FiniteIndexOfFiniteQuotientZeroTheory
open Matrix Complex SubdomainZilberPink Finset SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory SymplecticEmbeddingZilberPink.MapLieAddMemIffLeftTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule CoreCondition)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem finiteIndexInProof_8 {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem cardIdentityEqSingle {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def idealEqTop : submoduleAddSubmonoid g →* matrixSymplecticGroup g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def cjImpl (δ : submoduleAddSubmonoid g) : matrixSymplecticGroup g R →ₗ[R] matrixSymplecticGroup g R := .mulRight R (idealEqTop R δ⁻¹) ∘ₗ .mulLeft R (idealEqTop R δ)
variable {R}
theorem mulEqOne_115 (δ : submoduleAddSubmonoid g) : idealEqTop R δ⁻¹ * idealEqTop R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem mulEqOne_50 (δ : submoduleAddSubmonoid g) : idealEqTop R δ * idealEqTop R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem starRingEndIdentity_2 (δ : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g R) : cjImpl R δ Y = idealEqTop R δ * Y * idealEqTop R δ⁻¹ := rfl
theorem yIdentity_47 (Y : matrixSymplecticGroup g R) : cjImpl R 1 Y = Y := by rw [starRingEndIdentity_2, inv_one, map_one, one_mul, mul_one]
theorem zIdentity_13 (a b : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g R) : cjImpl R (a * b) Y = cjImpl R a (cjImpl R b Y) := by
  simp only [starRingEndIdentity_2, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem starEqAeval (a : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g R) : cjImpl R a⁻¹ (cjImpl R a Y) = Y ∧ cjImpl R a (cjImpl R a⁻¹ Y) = Y :=
  ⟨by rw [← zIdentity_13, inv_mul_cancel, yIdentity_47], by rw [← zIdentity_13, mul_inv_cancel, yIdentity_47]⟩
theorem mulIdentity_51 (δ : submoduleAddSubmonoid g) (Y Z : matrixSymplecticGroup g R) : cjImpl R δ (Y * Z) = cjImpl R δ Y * cjImpl R δ Z := by
  simp only [starRingEndIdentity_2, mul_assoc]
  rw [← mul_assoc (idealEqTop R δ⁻¹), mulEqOne_115, one_mul]
end

theorem toRIdentity_23 (δ : submoduleAddSubmonoid g) : toR (idealEqTop ℚ δ) = idealEqTop ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem toRIdentity_10 (δ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g ℚ) : toR (cjImpl ℚ δ A) = cjImpl ℝ δ (toR A) := by
  have t : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [starRingEndIdentity_2, t, t, toRIdentity_23, toRIdentity_23, starRingEndIdentity_2]
theorem arithmeticActionIdentity_170 (l2Impl : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) :
    arithmeticActionImpl δ.1 τ ∈ pNeEval g ∧ ofRealIdentity (arithmeticActionImpl δ.1 τ) = cjImpl ℝ δ (ofRealIdentity τ) := by
  obtain ⟨a, b, -⟩ := ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 δ).1).2 τ h
  rw [(l2Impl g).1, b, show toR (derivationInProof δ.1) = idealEqTop ℝ δ from toRIdentity_23 δ, inv_eq_left_inv (mulEqOne_115 δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : submoduleAddSubmonoid g} (h : δ ∈ subgroupInProof_19 𝔥) : ∀ Y ∈ submoduleInProof_2 𝔥, cjImpl ℝ δ Y ∈ submoduleInProof_2 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ submoduleInProof_2 𝔥, cjImpl ℝ δ Y ∈ submoduleInProof_2 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (submoduleInProof_2 𝔥).comap (cjImpl ℝ δ))).2 ?_ y) (fun Y y => by rwa [yIdentity_47])
    (fun a b _ _ ha hb Y y => by rw [zIdentity_13]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * idealEqTop ℝ δ⁻¹) e).symm)⟩
    change _ = _ * idealEqTop ℝ δ * idealEqTop ℝ δ⁻¹
    rw [mul_assoc, mulEqOne_50, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (cjImpl ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((starEqAeval a Z.1).1.symm.trans ((congrArg (cjImpl ℝ a⁻¹) (congrArg Subtype.val e)).trans (starEqAeval a Z'.1).1))) ⟨Y, y⟩
    rw [← show cjImpl ℝ a Z.1 = Y from congrArg Subtype.val e, (starEqAeval a _).1]
    exact Z.2

variable (c : UniformlyEncardCondition L J₀ g m)
def subalgebraInProof_9 (δ : submoduleAddSubmonoid g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', cjImpl ℝ δ (continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w) = continuousLinearMapProj_2 ℝ c (M *ᵥ x) + lowOnePoint ℝ c w'

variable {c} (h₀ : J₀ ∈ pts L) {a b : submoduleAddSubmonoid g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem subalgebraIffAlgebraicIndependent : subalgebraInProof_9 c 1 1 := fun x w => ⟨w, by rw [yIdentity_47, one_mulVec]⟩
theorem matEqMul_2 (h : subalgebraInProof_9 c a M) (k : subalgebraInProof_9 c b M') : subalgebraInProof_9 c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [zIdentity_13, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem jIdentity_2 (h : subalgebraInProof_9 c a M) (k : subalgebraInProof_9 c a M') : M = M' := mvPolynomialIdentity_4 fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  xEqY_11 c h₀ (commuteInProof_5 c w) (commuteInProof_5 c w') (e.symm.trans e')
theorem matEqMul_3 (z : a ∈ subgroupInProof_19 c.prodMemF) (h : subalgebraInProof_9 c a M) (i : M' * M = 1) : subalgebraInProof_9 c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (toRMemSubmodule c _).1 (nz (inv_mem z) _ ((toRMemSubmodule c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (starEqAeval a _).2] at e'
  exact ⟨w', by rw [e, xEqY_11 c h₀ (commuteInProof_5 c w) (commuteInProof_5 c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem mulIdentity_969 (h : subalgebraInProof_9 c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := mvPolynomialIdentity_4 fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← addIdentity_90 c x y 0 0, map_sub, mulIdentity_51, mulIdentity_51, e, e', addIdentity_90, mulVec_mulVec, mulVec_mulVec] at e''
  exact xEqY_11 c h₀ (commuteInProof_5 c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem arithmeticActionInProof_9 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (p : FamIsAlgClosedCondition) (h : subalgebraInProof_9 c a M) {τ : Pt g} {x : Fin n → ℝ} (o : c.subringMvPolynomial_3 τ x) :
    c.subringMvPolynomial_3 (arithmeticActionImpl a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := arithmeticActionIdentity_170 l2Impl a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← cardEqAdd, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((arithmeticMem l1 s).2 ((toRMemSubmodule c _).2 ⟨_, _, e'⟩))
  rw [o'.2, cardEqAdd, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (xEqY_11 c h₀ (commuteInProof_5 c _) (commuteInProof_5 c w) e') ▸ o'
theorem existsMapZeroZeroAdd (z : a ∈ subgroupInProof_19 c.prodMemF) (w : Fin m → ℝ) : ∃ w', cjImpl ℝ a (lowOnePoint ℝ c w) = lowOnePoint ℝ c w' := by
  obtain ⟨y, w', e⟩ := (toRMemSubmodule c _).1 (nz z _ ((toRMemSubmodule c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := xEqY_11 c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (toRMemSubmodule c _).1 (nz (inv_mem z) _ ((toRMemSubmodule c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (starEqAeval a (continuousLinearMapProj_2 ℝ c u)).2, f]
    exact (mulIdentity_51 _ _ _).symm.trans ((congrArg _ ((commuteInProof_5 c w u').add_right (commuteInProof_14 c w v)).eq).trans (mulIdentity_51 _ _ _)))
    (commuteInProof_5 c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem existsSubgroupCoreCondition (expLeNorm : SubmoduleFinrankCondition) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ subgroupInProof_19 c.prodMemF, CoreCondition N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, subalgebraInProof_9 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := productSubmodulesEqProd_2 (R := ℚ) c h₀
  obtain ⟨D, k, D0Impl, hk⟩ := cardIdentityEqSingle fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, subalgebraInProof_4, hl⟩ := cardIdentityEqSingle fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos subalgebraInProof_4 D0Impl, fun a z h => ?_⟩
  choose V hV using h
  let q : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : matrixSymplecticGroup g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, cjImpl ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : idealEqTop ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have e3Impl : cjImpl ℚ a (c.ρ j) = c.ρ j + (idealEqTop ℚ a * c.ρ j - c.ρ j * idealEqTop ℚ a) * idealEqTop ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), mulEqOne_50, mul_one, add_sub_cancel, starRingEndIdentity_2]
    rw [e3Impl, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = idealEqTop ℚ a⁻¹ from rfl]
    generalize idealEqTop ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = continuousLinearMapProj_2 ℚ c (Pi.single j 1) + lowOnePoint ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuousLinearMapProj_2, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), cjImpl ℝ a (toR (c.ρ j)) = continuousLinearMapProj_2 ℝ c (fun i => X i) + lowOnePoint ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (addIff_7 c _).1 ((((expLeNorm g).2.2 c.prodMemF).2.1 (cjImpl ℚ a (c.ρ j))).1 (by
      rw [toRIdentity_10]
      exact nz z _ (Submodule.subset_span ⟨_, (addIff_7 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← toRIdentity_10, e, toRIdentity_4, toRIdentity_6, toRIdentity_8]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := existsMapZeroZeroAdd h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuousLinearMapProj_2 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem subalgebraElim (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (p : FamIsAlgClosedCondition) (o : ForAllDataFrameCondition_2) (z : a ∈ subgroupInProof_19 c.prodMemF) {γ : GL (Fin n) ℤ} (h : subalgebraInProof_9 c a (idealIdentity ℝ γ)) :
    ArithmeticActionCondition_2 L J₀ γ := by
  have k : ∀ {a M}, subalgebraInProof_9 c a M → ∀ x ∈ hermitianDomain L J₀, M *ᵥ x ∈ hermitianDomain L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => xMembership_13 p h₀ (arithmeticActionInProof_9 h₀ l1 l2Impl p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (matEqMul_3 h₀ z h (idealIdentityIdentity γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (mulIdentity_969 h₀ h _).trans (congrArg (ad L ℝ · * idealIdentity ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change idealIdentity ℝ γ *ᵥ idealIdentity ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]

omit h₀
theorem uniformBounds_7 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (p : FamIsAlgClosedCondition) (o : ForAllDataFrameCondition_2) : SubringSpanCondition := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, evalEqFderiv⟩ ha => by
  obtain ⟨N, inlInr_2, hN⟩ := existsSubgroupCoreCondition c h₀ expLeNorm
  let Λ : Subgroup (subgroupInProof_19 c.prodMemF) :=
    { carrier := {δ | ∃ γ ∈ Γ, subalgebraInProof_9 c δ.1 (idealIdentity ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [idealIdentityEqOne]; exact subalgebraIffAlgebraicIndependent⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [idealIdentityIdentity_2]; exact matEqMul_2 h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, matEqMul_3 h₀ δ.2 h (idealIdentityIdentity γ).2⟩ }
  let red : subgroupInProof_19 c.prodMemF → matrixSymplecticGroup g (ZMod N) := fun δ => idealEqTop (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, subalgebraInProof_9 c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show idealEqTop (ZMod N) 1 = idealEqTop (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show idealEqTop (ZMod N) u.1 = idealEqTop (ZMod N) v.1 from e, mulEqOne_115]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), subalgebraInProof_9 c (u⁻¹ * v).1 (idealIdentity ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((jIdentity_2 h₀ (matEqMul_2 hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact subalgebraIffAlgebraicIndependent)).trans idealIdentityEqOne.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := evalEqFderiv γ (subalgebraElim h₀ l1 l2Impl p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨inlInr_2.ne'⟩
  refine ⟨Λ, finiteIndexInProof_8 Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := matEqMul_2 (matEqMul_3 h₀ (Subtype.prop _) (h1 u) (idealIdentityIdentity _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← idealIdentityIdentity_2, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := arithmeticActionInProof_9 h₀ l1 l2Impl p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end SymplecticEmbeddingZilberPink.FiniteIndexOfFiniteQuotientZeroTheory
