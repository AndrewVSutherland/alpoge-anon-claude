import P.ExplicitAbelianVarieties.ThetaFunctions.DotProductAddDifferentiableOn
import P.ExplicitAbelianVarieties.ThetaHeightBounds.EncardCondition

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def matrixInProof_361 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def finrankLeCard {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem sumIdentity_183 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem blockDiagonalIdentity {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem existsBlockDiagonal {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, finrankLeCard ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [finrankLeCard]⟩

omit [Fintype I] [DecidableEq I] in
private theorem iffAddSubgroupMemProd (a : ExplicitBoundsCarrier (Fin h)) :
    a ∈ submoduleInProof_55 (Fin h) ↔ ∀ i, finrankLeCard ε i a ∈ submoduleInProof_55 (Fin g) := by
  simp only [submoduleInProof_55, finrankLeCard, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem matrixInProof_397 (mvPowerSeriesPderiv : ∀ i, IsSymmPosDefCondition (Ω i)) :
    IsSymmPosDefCondition (matrixInProof_361 ε Ω) := by
  have hs : (matrixInProof_361 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (mvPowerSeriesPderiv i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixInProof_361 ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixInProof_361, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sumIdentity_183 ε]
  simp only [blockDiagonalIdentity]
  refine Finset.sum_pos' (fun i _ => (mvPowerSeriesPderiv i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (mvPowerSeriesPderiv _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sumIdentity_164 (a b : ExplicitBoundsCarrier (Fin h)) :
    explicitBounds_7 a b = ∑ i, explicitBounds_7 (finrankLeCard ε i a) (finrankLeCard ε i b) := by
  simp only [explicitBounds_7, sumIdentity_183 ε a.1, sumIdentity_183 ε a.2,
    Finset.sum_sub_distrib, finrankLeCard]

omit [DecidableEq I] in
private theorem sumIdentity_445 (a b : FinInProof (Fin h)) :
    explicitBounds a b = ∑ i, explicitBounds (finrankLeCard ε i a) (finrankLeCard ε i b) := by
  simp only [explicitBounds, sumIdentity_183 ε a.1, sumIdentity_183 ε a.2,
    Finset.sum_sub_distrib, finrankLeCard]

omit [DecidableEq I] in
private theorem sumEqProd_15 (t : I → ℂ) : expInProof_3 (∑ i, t i) = ∏ i, expInProof_3 (t i) := by
  simp only [expInProof_3, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem existsAddMonoidHomMk_4 :
    ∃ Q : ExplicitBoundsCarrier (Fin h) ⧸ submoduleInProof_55 (Fin h) ≃+ (I →
    ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)),
    ∀ (a : ExplicitBoundsCarrier (Fin h)) i, Q a i = (finrankLeCard ε i a : ExplicitBoundsCarrier (Fin g)) := by
  let φ : ExplicitBoundsCarrier (Fin h) →+ (I → ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (finrankLeCard ε i a : ExplicitBoundsCarrier (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := existsBlockDiagonal ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : submoduleInProof_55 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [iffAddSubgroupMemProd ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem latticeGtForm {F : I → FinInProof (Fin g) → ℂ} (hF : ∀ i,
    ActionCondition (Ω i) (submoduleInProof_55 _) q (F i)) :
    ActionCondition (matrixInProof_361 ε Ω) (submoduleInProof_55 _) q fun x => ∏ i, F i (finrankLeCard ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : FinInProof (Fin h)) (i : I) :
      (fun k => explicitBounds_3 (matrixInProof_361 ε Ω) a (ε.symm (k, i))) = explicitBounds_3 (Ω i)
        (finrankLeCard ε i a) :=
    congrArg (· + explicitBounds_5 (finrankLeCard ε i a).2) (blockDiagonalIdentity ε Ω
      (explicitBounds_5 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sumIdentity_183 ε (explicitBounds_5 a.1), Finset.mul_sum, sumEqProd_15,
      Finset.prod_mul_distrib]
    rfl
  · simp only [expDifferentiable, sumIdentity_445 ε, Complex.ofReal_sum, Finset.mul_sum,
      sumEqProd_15, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((iffAddSubgroupMemProd ε l).1 hl i))
      (finrankLeCard ε i a)

omit [DecidableEq I] in
theorem prodNeZero_4 {F : I → FinInProof (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : FinInProof (Fin h) => ∏ i, F i (finrankLeCard ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := existsBlockDiagonal ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

def NumberFieldFinrankCondition_37 (g d t : ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K), Module.finrank ℚ K ≤ d →
  topologicalKrullDimUnbotD A ≤ g → {P : AdditiveOverSpecCarrier A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : AlgebraMapCarrier_2 A | IsOfFinAddOrder P ∧ ∀ s : explicitBoundsDimCondition K, s • P = P}.encard ≤ t

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem encardBound_12 (X : SubgroupRingAutMatrixActionData g k Γ) (c₀ : c ≠ 0)
    {S T : Set (ExplicitBoundsCarrier (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have submoduleInProof_89 : ∀ y : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : FactorialCarrier (Fin g) (c * k),
    y = (k • explicitBounds_9 b : ExplicitBoundsCarrier (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      iffSubmodule_3.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (iffSubmodule_3.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) × FactorialCarrier (Fin g) (c * k)) :
    ExplicitBoundsCarrier (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • explicitBounds_9 x.2 : ExplicitBoundsCarrier (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := submoduleInProof_89 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def sizeBound (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem actInProof_5 (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((sizeBound c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (sizeBound c B G x))

private theorem computableGtSizeBound {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((sizeBound c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := IntEquivNatListReverseTheory.computableGt_44 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (IntEquivNatListReverseTheory.computableGtAdd .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (IntEquivNatListReverseTheory.computableGtAdd .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    IntEquivNatListReverseTheory.computableGtPow_4 (IntEquivNatListReverseTheory.computableGtMul a k) .fst
  IntEquivNatListReverseTheory.computableGt_23 (IntEquivNatListReverseTheory.computableGtPow_8 (h := sizeBound c B)
    ((IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtMul k k) a).pair
      (IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGt_23 .snd)
      (IntEquivNatListReverseTheory.computableGtAdd (IntEquivNatListReverseTheory.computableGtAdd b
      (IntEquivNatListReverseTheory.computableGtMul p p)) (.const 1)))) .succ (.const _))

theorem encardLeSizeBound (restrict : EncardCondition_2) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : SubgroupRingAutMatrixActionData g k ⊤), g + k ≤ t → X.isLocalRingIdentity.encard ≤ B t ∨
      ∃ p, X.LinearMatrixAdjointActionData p (c t) ∧ ∀ y ∈ X.isLocalRingIdentity, ∃ a, c t • y = (p a : ExplicitBoundsCarrier (Fin g)))
    (G j a : ℕ) (X : SubgroupRingAutMatrixActionData g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.isLocalRingIdentity.encard ≤ ((sizeBound c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (actInProof_5 c B G j
        (sizeBound c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (sizeBound c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((encardBound_12 X (c₀ (G + k)) (T := {y ∈ X.isLocalRingIdentity | ∃ a,
      y = (p a : ExplicitBoundsCarrier (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.isLocalRingIdentity.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem ringHomLeIsOfFinAddOrder {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) :
    {P : AdditiveOverSpecCarrier A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : AlgebraMapCarrier_2 A | IsOfFinAddOrder P ∧ ∀ s : explicitBoundsDimCondition K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := AdditiveOverSpecCarrier.toFunAdditive A (algebraMap K AlgebraicClosureCarrier) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      AdditiveOverSpecCarrier.ext ?_⟩) fun P _ Q _ e => AdditiveOverSpecCarrier.ext ?_
  · change specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ specInProof_5 (algebraMap K AlgebraicClosureCarrier) ≫ P.specInProof_2 =
      specInProof_5 (algebraMap K AlgebraicClosureCarrier) ≫ P.specInProof_2
    rw [← Category.assoc, specInProof_5, specInProof_5, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      algebraMapIdentity_65]
  · have : Flat (specInProof_5 (algebraMap K AlgebraicClosureCarrier)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (specInProof_5 (algebraMap K AlgebraicClosureCarrier)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (specInProof_5 (algebraMap K AlgebraicClosureCarrier))
    exact (cancel_epi (specInProof_5 (algebraMap K AlgebraicClosureCarrier))).1 (congrArg AdditiveOverSpecCarrier.specInProof_2 e)

theorem existsComputable (start : ComputableNumberFieldCondition_6) (induced : IndexEncardCondition) (zero : PrimeIsAlgClosedCondition_2)
    (restrict : EncardCondition_2) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : SubgroupRingAutMatrixActionData g k ⊤), g + k ≤ t → X.MvPolynomialTotalDegreeCondition_7 (r t) → X.isLocalRingIdentity.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      NumberFieldFinrankCondition_37 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : SubgroupRingAutMatrixActionData g 1 ⊤), g ≤ G → X.isLocalRingIdentity.encard ≤ T G := by
    refine ⟨_, fun hc => computableGtSizeBound (c := fun t => (H (t + r t)).factorial)
      (IntEquivNatListReverseTheory.computableGtFactorial_3 (hH.comp (IntEquivNatListReverseTheory.computableGtAdd .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (encardLeSizeBound restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtMul (.const 8) .fst)
      (hD.comp (IntEquivNatListReverseTheory.computableGtAdd .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(ringHomLeIsOfFinAddOrder A).trans k, k⟩

end ExplicitAbelianVarieties

end
