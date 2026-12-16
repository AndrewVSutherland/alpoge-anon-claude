import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem PrimesPminLogPminData.depGt {P Q : ℕ → Prop} (h : PrimesPminLogPminData P) (h' : PrimesPminLogPminData Q) : PrimesPminLogPminData fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem PrimesPminLogPminData.mono {P Q : ℕ → Prop} (h : PrimesPminLogPminData P) (h' : ∀ M, 0 < M → P M → Q M) : PrimesPminLogPminData Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem existsFilter_4 {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem mvPolynomialIdentity_2 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem evalIff_2 {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.mvPolynomialIsHomogeneous_3 θ K) {a b : A}
    (h : IdealIndRenameBindData (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, mvPolynomialIdentity_2 hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem detLogIdentity_2 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : IdealIndRenameBindData (θ a) (θ b)) :
    F.detLog X θ K b = F.detLog X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [evalIff_2 hf h]
theorem aMemDetLog {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.detLog X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem xMemDetLog {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K) (F.detLog X θ K a) :=
  ⟨{f ∈ F.mvPolynomialIsHomogeneous_3 θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem detLogIdentity {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K) V) (h : a ∈ V) : F.detLog X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem closedClosedSubset {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.mvPolynomialIsHomogeneous_3 θ K ⊆ F.mvPolynomialIsHomogeneous_3 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem closedInProof {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K) V) : F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (closedClosedSubset θ h), b⟩

theorem algebraicNumbersIffIsAlgebraic {x : ℂ} : x ∈ F.AlgebraicNumbersImpl ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.AlgebraicNumbersImpl := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem algebraicNumbersCountable_2 : (F.AlgebraicNumbersImpl : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => algebraicNumbersIffIsAlgebraic.1 h
instance : Countable F.AlgebraicNumbersImpl := algebraicNumbersCountable_2.to_subtype
theorem xMemK {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem isAlgebraicInProof_34 (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.AlgebraicNumbersImpl) : IsAlgebraic E x := (algebraicNumbersIffIsAlgebraic.1 h).tower_top E
theorem algebraicClosureLeMvPolynomial (K : Subfield ℂ) [IsAlgClosed K] : F.AlgebraicNumbersImpl ≤ K := fun _ h => xMemK (isAlgebraicInProof_34 K h)
theorem algebraicNumbersMembership_4 (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.AlgebraicNumbersImpl) : σ x ∈ F.AlgebraicNumbersImpl :=
  algebraicNumbersIffIsAlgebraic.2 ((algebraicNumbersIffIsAlgebraic.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem finiteDimensionalLeAlgebraic {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.AlgebraicNumbersImpl) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.AlgebraicNumbersImpl := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (algebraicNumbersIffIsAlgebraic.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem powMemAlgebraicNumbers {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgebraicNumbersImpl := by
  refine algebraicNumbersIffIsAlgebraic.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem specIff {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem overBind {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := specIff.1 h
  choose f' hf' using fun i => specIff.1 (hf i)
  exact specIff.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem overMvPolynomial {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := specIff.2 ⟨X i, map_X _ _⟩
theorem overMvPolynomial_2 {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  specIff.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := specIff.1 h
  obtain ⟨Q, rfl⟩ := specIff.1 h'
  exact specIff.2 ⟨P * Q, map_mul _ _ _⟩
theorem evalIdentity_8 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem OverEvalCondition.accCard {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : OverEvalCondition K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    OverEvalCondition K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [evalIdentity_8] using h _ (overBind hP f hf)
theorem OverEvalCondition.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : OverEvalCondition K 𝒰 x ξ)
    (e : σ → τ) : OverEvalCondition K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.accCard (fun i => X (e i)) fun i => overMvPolynomial K _
theorem evalDistinct_2 {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (specIff.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem neIffMvPolynomialLe (hR : ratFuncAlgebraicClosure) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.detLog X θ K b) : finrankLeMinpoly K (θ a) ≤ finrankLeMinpoly K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, overMvPolynomial K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := evalDistinct_2 (specIff.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem iffDivZeroZeroMem (hR : ratFuncAlgebraicClosure) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    finrankLeMinpoly K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ finrankLeMinpoly K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (xMemK ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem unfoldAlgebraicIndependentLe (hR : ratFuncAlgebraicClosure) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsAlgebraicDetIdentityCondition K x y) : finrankLeMinpoly K y ≤ finrankLeMinpoly K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem integralBoundBound_2 {G : ℕ} {𝔩 lieInProof_138 : Lie G} (h : 𝔩 ≤ lieInProof_138) : integralBound 𝔩 ≤ integralBound lieInProof_138 := Submodule.span_mono (Set.image_mono h)
theorem minpolyIdentityBound {G : ℕ} {𝔩 lieInProof_138 : Lie G} (h : 𝔩 ≤ lieInProof_138) (T : Pt G) : minpolyIdentity 𝔩 T ≤ minpolyIdentity lieInProof_138 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem submoduleSubmoduleInclusion {𝔩 lieInProof_138 : Lie (g + r)} (h : 𝔩 ≤ lieInProof_138) (T : Pt (g + r)) : submoduleSubmodule 𝔩 T ⊆ submoduleSubmodule lieInProof_138 T := fun _ a => ⟨a.1, integralBoundBound_2 h a.2⟩
theorem yMemSubmoduleSubmodule (𝔩 : Lie (g + r)) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : T ∈ submoduleSubmodule 𝔩 T := ⟨h, by simp⟩
theorem IntegralIdentityLogCondition.submoduleSubmoduleIff {𝔥 : Lie (g + r)} {T₀ T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T₀) : T ∈ submoduleSubmodule 𝔥 T₀ ↔ IntegralIdentityLogCondition 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (integralBound 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (integralBound 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem IntegralIdentityLogCondition.matrixIdentity_28 {𝔥 : Lie (g + r)} {T₀ T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T₀) (h' : IntegralIdentityLogCondition 𝔥 T) : submoduleSubmodule 𝔥 T = submoduleSubmodule 𝔥 T₀ := by
  ext x; rw [h.submoduleSubmoduleIff, h'.submoduleSubmoduleIff]
theorem IntegralIdentityLogCondition.up {𝔥 lieInProof_140 : Lie (g + r)} {T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T) (hl : 𝔥 ≤ lieInProof_140) (hp : ∀ A ∈ lieInProof_140, LowLieCondition A) : IntegralIdentityLogCondition lieInProof_140 T :=
  ⟨h.1, hp, integralBoundBound_2 hl h.2.2⟩
theorem arithmeticActionEqEval {G : ℕ} (T : Pt G) : arithmeticActionImpl (1 : submoduleAddSubmonoid G).1 T = T := by
  have : ((1 : submoduleAddSubmonoid G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticActionImpl, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem xMembership {G : ℕ} (Γ : Subgroup (submoduleAddSubmonoid G)) {X : Set (Pt G)} {T : Pt G} (h : T ∈ X) : T ∈ fixedFieldMemIcc Γ X :=
  ⟨1, Γ.one_mem, T, h, (arithmeticActionEqEval T).symm⟩
theorem lieSubset {G : ℕ} (Γ : Subgroup (submoduleAddSubmonoid G)) {X Y : Set (Pt G)} (h : X ⊆ Y) : fixedFieldMemIcc Γ X ⊆ fixedFieldMemIcc Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem prodLeDegree {𝔩 : Lie (g + r)} {N N' : ℕ} (h : TotalDegreeCondition 𝔩 N) (hN : N ≤ N') : TotalDegreeCondition 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem mulIdentity_12 {G : ℕ} (γ δ : submoduleAddSubmonoid G) : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem mulEqOne_9 {G : ℕ} (γ : submoduleAddSubmonoid G) : derivationInProof γ⁻¹.1 = (derivationInProof γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← mulIdentity_12, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem derivationInProof_5 {G : ℕ} (γ : submoduleAddSubmonoid G) {𝔩 lieInProof_138 : Lie G} (h : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) : numberFieldHeight (derivationInProof γ⁻¹.1) lieInProof_138 𝔩 := fun A => by
  have e : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
    rw [← mulIdentity_12, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← mulEqOne_9, ← mulEqOne_9, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem haInProof (h5 : LieIntegralBoundCondition) (h9Impl : LieSubmoduleSubmoduleCondition_4) : LieSubCondition := by
  intro g r 𝔮 𝔟 lieInProof_139 𝔲 subInProof_23 a a' s hu ha hw ha'
  obtain ⟨⟨l1, l2Impl, expLeNorm, logLeMul⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, LowLieCondition A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, IntegralIdentityLogCondition 𝔮 T → SubSubmoduleCondition 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans l2Impl)
  have inlEqMvPolynomial : ∀ 𝔥 T, IntegralIdentityLogCondition 𝔥 T → SubSubmoduleCondition 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have aMembership : IntegralIdentityLogCondition 𝔮 a' := ha'.up expLeNorm ha.2.1
  obtain ⟨hEdge, wbImpl, submoduleInProof_8⟩ := (h9Impl g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (h9Impl g r lieInProof_139 a'' (inlEqMvPolynomial _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up expLeNorm ha.2.1))
  have m' : minpolyIdentity (lieInProof_139 ⊓ 𝔟) a' = Module.finrank ℚ subInProof_23 := by
    rw [← m'']
    refine ((h9Impl g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((h9Impl g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.submoduleSubmoduleIff.2 ha', hw⟩
  have subIsSymm : ∀ S ∈ subInProof_23, S.IsSymm := fun S hS => by
    have := (pb _ ((logLeMul.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [SubringIsHomogeneousOneData, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' aMembership.1).2.2.2.2.2 subInProof_23 subIsSymm
  have matrixIdentity_5 : ∀ T 𝔥, IntegralIdentityLogCondition 𝔥 T → subDep T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : lieInProof_2 𝔲 a ≤ 𝔮 := sup_le (matrixIdentity_5 _ _ ha) (hu.trans l1)
  have primrecGtUnpair : lieInProof_2 subInProof_23 a' ≤ lieInProof_139 := sup_le (matrixIdentity_5 _ _ ha') (logLeMul.trans inf_le_left)
  have A1 : IntegralIdentityLogCondition (lieInProof_2 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : IntegralIdentityLogCondition (lieInProof_2 subInProof_23 a') a' := (f a' aMembership.1).1.up le_sup_left fun A h => ha'.2.1 A (primrecGtUnpair h)
  have s1 := ((h9Impl g r 𝔟 a (nb a ha)).2.2.2.1 _ (inlEqMvPolynomial _ _ A1)).2.2.2.2 (u1.trans l2Impl)
  have s2 := ((h9Impl g r 𝔟 a' hEdge).2.2.2.1 _ (inlEqMvPolynomial _ _ A2)).2.2.2.2 (primrecGtUnpair.trans (expLeNorm.trans l2Impl))
  have B1Impl : IntegralIdentityLogCondition (𝔟 ⊔ lieInProof_2 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have B2Impl : IntegralIdentityLogCondition (𝔟 ⊔ lieInProof_2 subInProof_23 a') a' := A2.up le_sup_right s2.1.2.1
  have hLieEqLeSupLeft : IntegralIdentityLogCondition (𝔟 ⊔ lieInProof_2 𝔲 a) a' := B1Impl.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_left _ hw)
  have AnalyticAtCondition_6 : IntegralIdentityLogCondition (𝔟 ⊔ lieInProof_2 subInProof_23 a') a := B2Impl.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_left _ (wbImpl ▸ yMemSubmoduleSubmodule 𝔟 ha.1))
  have e : 𝔟 ⊔ lieInProof_2 subInProof_23 a' = 𝔟 ⊔ lieInProof_2 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (matrixIdentity_5 _ _ hLieEqLeSupLeft) ((logLeMul.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (matrixIdentity_5 _ _ AnalyticAtCondition_6) (hu.trans le_sup_left)))
  have e1 := ((h9Impl g r _ a s1.1).2.1 a' (B1Impl.submoduleSubmoduleIff.2 hLieEqLeSupLeft)).2.2
  have e2 : minpolyIdentity (𝔟 ⊓ lieInProof_2 subInProof_23 a') a' = Module.finrank ℚ subInProof_23 :=
    le_antisymm (m' ▸ minpolyIdentityBound (le_inf (inf_le_right.trans primrecGtUnpair) inf_le_left) _)
      (mu ▸ minpolyIdentityBound (le_inf (logLeMul.trans inf_le_right) le_sup_right) _)
  have t := (h9Impl g r 𝔟 a' hEdge).2.2.2.1 _ (inlEqMvPolynomial _ _ ha')
  have s3Impl := t.2.2.2.2 (expLeNorm.trans l2Impl)
  have e3Impl : minpolyIdentity 𝔮 a' ≤ minpolyIdentity (𝔟 ⊔ lieInProof_139) a' := by
    refine le_trans (((h9Impl g r 𝔮 a' (inlEqMvPolynomial _ _ aMembership)).2.2.2.1 _ s3Impl.1).2.2.2.1.1 fun T hT => ?_) (minpolyIdentityBound inf_le_right _)
    have hT' := aMembership.submoduleSubmoduleIff.1 hT
    obtain ⟨T', w1Impl, w2Impl, -⟩ := ex T hT'
    refine (ha'.up le_sup_right s3Impl.1.2.1).submoduleSubmoduleIff.2 ⟨hT.1, s3Impl.1.2.1, ?_⟩
    simpa using (integralBound (𝔟 ⊔ lieInProof_139)).sub_mem (integralBoundBound_2 le_sup_right w2Impl.2.2) (integralBoundBound_2 le_sup_left w1Impl.2)
  have e4 := minpolyIdentityBound (sup_le l1 expLeNorm) a'
  have e5 := ((h9Impl g r 𝔮 a (inlEqMvPolynomial _ _ ha)).2.1 a' (ha.submoduleSubmoduleIff.2 aMembership)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have hPowEqAddNonneg := s3Impl.2
  rw [e] at s2'
  rw [inf_comm] at m' logLeMul
  refine ⟨by omega, by omega, ?_⟩
  rw [← wbImpl, ← t.2.1]
  refine Set.Subset.antisymm (((h9Impl g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (submoduleSubmoduleInclusion logLeMul _)
  rw [m', ← mu]; exact minpolyIdentityBound (le_inf logLeMul le_rfl) _
end OptimalSubvarieties
