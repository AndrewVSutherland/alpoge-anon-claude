import P.MixedShimuraVarieties.JacobiForms.IsSymmDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def DifferentiableOnMatrixCondition_3 (f : Pt (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ detEqUniv g r}
def charPIsLocalRing (μ : subalgebraInProof_3 r ℚ) (S : Pt r) : ℂ := eeImpl (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem addEqMul_19 (μ : subalgebraInProof_3 r ℚ) (S S' : Pt r) : charPIsLocalRing μ (S + S') = charPIsLocalRing μ S * charPIsLocalRing μ S' := by
  rw [charPIsLocalRing, Matrix.mul_add, trace_add]; exact colIdentityMemValuationSubring.addEqMul _ _
theorem addEqMul_53 (μ μ' : subalgebraInProof_3 r ℚ) (S : Pt r) : charPIsLocalRing (μ + μ') S = charPIsLocalRing μ S * charPIsLocalRing μ' S := by
  rw [charPIsLocalRing, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact colIdentityMemValuationSubring.addEqMul _ _
theorem oneIdentity_173 (S : Pt r) : charPIsLocalRing 0 S = 1 := by simp [charPIsLocalRing, eeImpl]
theorem oneIdentity_112 (μ : subalgebraInProof_3 r ℚ) : charPIsLocalRing μ 0 = 1 := by simp [charPIsLocalRing, eeImpl]
theorem normEqExp_5 (μ : subalgebraInProof_3 r ℚ) (S : Pt r) : ‖charPIsLocalRing μ S‖ = Real.exp (-(2 * Real.pi * (matrixInProof_4 μ * S.map im).trace)) := by
  rw [charPIsLocalRing, eeImpl, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, matrixInProof_4, im_sum, re_sum]
theorem normLeExp_14 (μ : subalgebraInProof_3 r ℚ) (S : Pt r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖charPIsLocalRing μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [normEqExp_5, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure valuationSubringInProof_5 (M k : ℕ) (μ : subalgebraInProof_3 r ℚ) (f : Pt (g + r) → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableOnMatrixCondition_3 f
  idx : ∀ T ∈ detEqUniv g r, ∀ S : Pt r, S.IsSymm → f (T + distBound_6 g S) = charPIsLocalRing μ S * f T
  valuationLePow : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ detEqUniv g r, ‖f T‖ ≤ C * ‖spanBound M (rankLeMinpoly T)‖ ^ k * ‖charPIsLocalRing μ (ssImpl T)‖
variable {M k k' : ℕ} {μ μ' : subalgebraInProof_3 r ℚ} {f f' : Pt (g + r) → ℂ} {Q Q' Q'' : Set (subalgebraInProof_3 r ℚ)}
theorem valuationSubringInProof_5.add (h : valuationSubringInProof_5 M k μ f) (h' : valuationSubringInProof_5 M k μ f') : valuationSubringInProof_5 M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.valuationLePow
  obtain ⟨C', p', b'⟩ := h'.valuationLePow
  refine ⟨h.differentiableAtGtTop.add h'.differentiableAtGtTop, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem valuationSubringInProof_5.mul (h : valuationSubringInProof_5 M k μ f) (h' : valuationSubringInProof_5 M k' μ' f') : valuationSubringInProof_5 M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.valuationLePow
  obtain ⟨C', p', b'⟩ := h'.valuationLePow
  refine ⟨h.differentiableAtGtTop.mul h'.differentiableAtGtTop, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, addEqMul_53]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, addEqMul_53, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem valuationSubringInProof_5.const (c : ℂ) : valuationSubringInProof_5 M 0 0 (fun _ : Pt (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [oneIdentity_173], ‖c‖, norm_nonneg _, by simp [oneIdentity_173]⟩
theorem valuationSubringInProof_5.ackMembership : valuationSubringInProof_5 M 0 0 (1 : Pt (g + r) → ℂ) := valuationSubringInProof_5.const 1
theorem valuationSubringInProof_5.aevalIff : valuationSubringInProof_5 M k μ (0 : Pt (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem valuationSubringInProof_5.smul (c : ℂ) (h : valuationSubringInProof_5 M k μ f) : valuationSubringInProof_5 M k μ (c • f) := by
  have := (valuationSubringInProof_5.const c).mul h
  rwa [zero_add, zero_add] at this
theorem valuationSubringInProof_5.pow (h : valuationSubringInProof_5 M k μ f) (n : ℕ) : valuationSubringInProof_5 M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using valuationSubringInProof_5.ackMembership
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem valuationSubringInProof_5.inlMemInr {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → subalgebraInProof_3 r ℚ} {f : ι → Pt (g + r) → ℂ}
    (h : ∀ i, valuationSubringInProof_5 M (k i) (μ i) (f i)) : valuationSubringInProof_5 M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuationSubringInProof_5.ackMembership
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def submoduleInProof_61 (g M k : ℕ) (Q : Set (subalgebraInProof_3 r ℚ)) : Submodule ℂ (Pt (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, valuationSubringInProof_5 M k μ f}
theorem valuationSubringInProof_5.submoduleSubmodule (h : valuationSubringInProof_5 M k μ f) (m : μ ∈ Q) : f ∈ submoduleInProof_61 g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem submoduleMembership_56 (φ : (Pt (g + r) → ℂ) →ₗ[ℂ] Pt (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, valuationSubringInProof_5 M k μ f → φ f ∈ submoduleInProof_61 g M k' Q')
    (m : f ∈ submoduleInProof_61 g M k Q) : φ f ∈ submoduleInProof_61 g M k' Q' :=
  (Submodule.span_le (p := (submoduleInProof_61 g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem mulMemSubmodule_52 (h : f ∈ submoduleInProof_61 g M k Q) (h' : f' ∈ submoduleInProof_61 g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ submoduleInProof_61 g M (k + k') Q'' :=
  submoduleMembership_56 (LinearMap.mulRight ℂ f') (fun μ a f b => submoduleMembership_56 (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').submoduleSubmodule (q μ a μ' a')) h') h
def SubalgebraEndIdemSupportIdentityData (𝒬 : ℕ → Set (subalgebraInProof_3 r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem prodMemSubmodule_2 {𝒬 : ℕ → Set (subalgebraInProof_3 r ℚ)} (q : SubalgebraEndIdemSupportIdentityData 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → Pt (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ submoduleInProof_61 g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ submoduleInProof_61 g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuationSubringInProof_5.ackMembership.submoduleSubmodule q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact mulMemSubmodule_52 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem powMemSubmodule_4 {𝒬 : ℕ → Set (subalgebraInProof_3 r ℚ)} (q : SubalgebraEndIdemSupportIdentityData 𝒬) {d : ℕ} (h : f ∈ submoduleInProof_61 g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ submoduleInProof_61 g M (n * k) (𝒬 (n * d)) := by
  simpa using prodMemSubmodule_2 q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem evalMemSubmodule {𝒬 : ℕ → Set (subalgebraInProof_3 r ℚ)} (q : SubalgebraEndIdemSupportIdentityData 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : Pt (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ submoduleInProof_61 g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ submoduleInProof_61 g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact prodMemSubmodule_2 q _ fun i _ => powMemSubmodule_4 q (h i) _
theorem valuationSubringEqSupport (h : f ∈ submoduleInProof_61 g M k Q) : ∃ c : subalgebraInProof_3 r ℚ →₀ (Pt (g + r) → ℂ), (∀ μ, valuationSubringInProof_5 M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : subalgebraInProof_3 r ℚ →₀ (Pt (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, valuationSubringInProof_5.aevalIff]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => valuationSubringInProof_5.aevalIff, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def aevalIdentity_3 (μ : subalgebraInProof_3 r ℚ) : Multiplicative (Pt r) →* ℂ where
  toFun S := charPIsLocalRing μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [oneIdentity_112]
  map_mul' S S' := by rw [← addEqMul_19, toAdd_mul, transpose_add]; congr 1; abel
theorem normDFunLikeEq (h : μ.IsSymm) (h' : μ'.IsSymm) (e : aevalIdentity_3 μ = aevalIdentity_3 μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : subalgebraInProof_3 r ℚ, ν.IsSymm → (matrixInProof_4 ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [matrixInProof_4, s.apply i j, two_mul]
  change ‖charPIsLocalRing μ _‖ = ‖charPIsLocalRing μ' _‖ at this
  rw [normEqExp_5, normEqExp_5, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def IsAlgebraicInlIdentityCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (k : ℕ) (f : Pt (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ detEqUniv g r, f (arithmeticActionImpl γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : LstSubgroupCondition) {Γ : Subgroup (submoduleAddSubmonoid (g + r))} (hΓ : ∀ γ ∈ Γ, baseVarInProof γ) (h : f ∈ submoduleInProof_61 g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : IsAlgebraicInlIdentityCondition Γ k f) : ∃ (s : Finset (subalgebraInProof_3 r ℚ)) (c : subalgebraInProof_3 r ℚ → Pt (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ valuationSubringInProof_5 M k' μ (c μ) ∧ IsAlgebraicInlIdentityCondition Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := valuationSubringEqSupport h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (Pt r)) ℂ).comp (fun ν : c.support => aevalIdentity_3 ν.1)
    fun a b e => Subtype.ext (normDFunLikeEq (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (arithmeticActionImpl γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have subIsSymm := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.arithmeticActionIdentity_3 hT subIsSymm
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.aevalMemO (hΓ γ hγ) hT) _ subIsSymm, (w ν).idx _ hT _ subIsSymm]
  change _ * charPIsLocalRing _ _ = _
  ring

def idealInProof (k : ℕ) (γ : submoduleAddSubmonoid (g + r)) : (Pt (g + r) → ℂ) →ₗ[ℂ] Pt (g + r) → ℂ where
  toFun f T := f (arithmeticActionImpl γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem valuationSubringInProof_5.idealInProof (H : LstSubgroupCondition) {𝒯} (l : MatrixZModCondition g M 𝒯) {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ) (h : valuationSubringInProof_5 M (2 * k) μ f) :
    valuationSubringInProof_5 M (2 * k) μ (idealInProof k γ f) := by
  obtain ⟨C, c0, b⟩ := h.valuationLePow
  refine ⟨((h.differentiableAtGtTop.comp (arithmeticActionGt_3 γ.1 fun T a => H.matrixNeZero_3 p a) fun T a => H.aevalMemO p a).mul
    (((differentiableAtGtDet (A := fun T => den γ.1 (Matrix.of T)) (matrixGt_45 _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.matrixNeZero_3 p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.arithmeticActionIdentity_3 a s).2.2.2 γ p).1, ((H.arithmeticActionIdentity_3 a s).2.2.2 γ p).2, h.idx _ (H.aevalMemO p a) S s, mul_div_assoc]
  · have := b _ (H.aevalMemO p a)
    rw [H.spanBoundEqDen l p a, normEqExp_5, H.addIdentity_165 p a, ← normEqExp_5] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.matrixNeZero_3 p a)) k)]
    exact this.trans_eq (by ring)

theorem expIdentity_10 (H : LstSubgroupCondition) {𝒯} (l : MatrixZModCondition g M 𝒯) {Γ Γ₁ : Subgroup (submoduleAddSubmonoid (g + r))} (hΓ : ∀ γ ∈ Γ, baseVarInProof γ)
    (singleMembership : ∃ G : Set (submoduleAddSubmonoid (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (subalgebraInProof_3 r ℚ)} (q : SubalgebraEndIdemSupportIdentityData 𝒬) {d : ℕ} (h : f ∈ submoduleInProof_61 g M (2 * k) (𝒬 d)) (i : IsAlgebraicInlIdentityCondition Γ₁ k f) :
    ∃ n, ∃ F ∈ submoduleInProof_61 g M (2 * (n * k)) (𝒬 (n * d)), IsAlgebraicInlIdentityCondition Γ (n * k) F ∧
      ∀ T ∈ detEqUniv g r, F T = 0 ↔ ∃ γ ∈ Γ, f (arithmeticActionImpl γ.1 T) = 0 := by
  obtain ⟨G, subgroupInProof_16, singleMembership⟩ := singleMembership
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((subgroupInProof_16.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := singleMembership γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have k1Impl : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ detEqUniv g r, idealInProof k δ f (arithmeticActionImpl γ.1 T) = (den γ.1 T).det ^ k * idealInProof k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.matrixNeZero_3 (hΓ γ a) t
      rw [H.addMemIsUnitNonsingInvIff (hΓ γ a) (hΓ δ b) t, H.denIdentity_3 (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have k2Impl : ∀ γ : Γ, ∀ T ∈ detEqUniv g r,
      idealInProof k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = idealInProof k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.matrixNeZero_3 b (H.aevalMemO a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.addMemIsUnitNonsingInvIff a b t, H.denIdentity_3 a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.aevalMemO a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, idealInProof k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := prodMemSubmodule_2 q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      submoduleMembership_56 (idealInProof k (x.out : Γ).1⁻¹) (fun μ a f b => (b.idealInProof H l (hΓ _ (Γ.inv_mem x.out.2))).submoduleSubmodule a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => idealInProof k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [k1Impl γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, k2Impl _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, idealInProof k γ f T = 0 ↔ f (arithmeticActionImpl γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.matrixNeZero_3 (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [k2Impl _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end OptimalSubvarieties.JacobiForms
