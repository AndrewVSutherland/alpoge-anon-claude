import P.MixedShimuraVarieties.MixedCaseAssembly.ContainsSpecialLinearNumberField

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem addEqMul_22 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem sumEqProd_17 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem mulEqPow_14 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem isAlgebraicAdjoin_3 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem isAlgebraicInProof_5 {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem algebraMapMembership_2 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ detIdentity_2 K x :=
  (le_sup_right : _ ≤ detIdentity_2 K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def aevalEqZero {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem addEqMul_50 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : aevalEqZero x (β + γ) = aevalEqZero x β * aevalEqZero x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem sumEqProd_3 {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : aevalEqZero x (∑ i ∈ s, f i) = ∏ i ∈ s, aevalEqZero x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aevalEqZero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, addEqMul_50, ih]
theorem castSuccIdentity {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : aevalEqZero x (β.mapDomain f) = aevalEqZero (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem toNatIdentity_2 {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : aevalEqZero (fun k => x k * t k) β = aevalEqZero x β * aevalEqZero t β := by
  simp only [aevalEqZero, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem detIdentityMembership_2 {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (K : Subfield ℂ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    {β β' : elimAddCases g r M →₀ ℕ} (h : DegreeSumCondition 𝔲 β β') : aevalEqZero (co M T) β / aevalEqZero (co M T) β' ∈ detIdentity_2 K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : aevalEqZero (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← addEqMul_50, ← addEqMul_50, e1, e2, sumEqProd_3, sumEqProd_3, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => algebraMapMembership_2 K (D.θ T) (j' i) (j i)
theorem mapDomainInProof_3 {r' M : ℕ} {𝔲 : Sub r} {subInProof_188 : Sub r'} (f : elimAddCases g r M → elimAddCases g r' M)
    (hf : ∀ S' ∈ subInProof_188, ∃ S ∈ 𝔲, ∀ k, inlIdentity (f k).1 ⬝ᵥ S' *ᵥ inlIdentity (f k).1 = inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1)
    {β β' : elimAddCases g r M →₀ ℕ} (h : DegreeSumCondition 𝔲 β β') : DegreeSumCondition subInProof_188 (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : elimAddCases g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem castAddIdentity_10 (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem mulEqCastAdd (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, castAddIdentity_10 hA]
theorem mulEqSubmatrix_2 (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem mulEqOne_80 : A * Aᵀ = 1 := by
  have := mulEqSubmatrix_2 hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem mulEqS (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mulEqOne_80 hA, Matrix.one_mul, Matrix.mul_assoc, mulEqOne_80 hA, Matrix.mul_one]
end
theorem castAddIdentity_2 (n : ℕ) (i : Fin r) (j) : finrankStrictBound r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem matrixEqCastAdd (n : ℕ) (i : Fin r) (j) : matrixInProof_4 (finrankStrictBound r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [matrixInProof_4, map_apply, castAddIdentity_2]; split_ifs <;> simp
theorem matrixEqCastAdd_2 (n : ℕ) (i : Fin r) (j) : matrixInProof_12 (matrixInProof_4 (finrankStrictBound r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [matrixInProof_12, map_apply, matrixEqCastAdd]; split_ifs <;> simp
theorem castAddNeNatAdd_3 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem inlIdentityIdentity_2 {n : ℕ} (o : Ox (r + n)) : ∃ o₁ : Ox r, ∀ i, inlIdentity o (Fin.castAdd n i) = inlIdentity o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [inlIdentity]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [inlIdentity, castAddNeNatAdd_3]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [inlIdentity, castAddNeNatAdd_3]⟩
    | right b => exact ⟨none, fun i => by simp [inlIdentity, castAddNeNatAdd_3]⟩
theorem inlIdentityEqZero (n : ℕ) (o₁ : Ox r) : ∃ o : Ox (r + n), (∀ i, inlIdentity o (Fin.castAdd n i) = inlIdentity o₁ i) ∧
    ∀ j, inlIdentity o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [inlIdentity],
      fun j => by simp [inlIdentity, (castAddNeNatAdd_3 _ _).symm]⟩
theorem inlIdentityIdentity_3 (o : Ox r) (j : Fin r) : inlIdentity o j = 0 ∨ inlIdentity o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [inlIdentity, Option.elim]; split_ifs <;> simp

theorem distBoundEqMorGt (l : submoduleFrame) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) :
    T + distBound_6 g S ∈ detEqUniv g r ∧ rankLeMinpoly (T + distBound_6 g S) = rankLeMinpoly T ∧ morGt (T + distBound_6 g S) = morGt T ∧
      ssImpl (T + distBound_6 g S) = ssImpl T + S := by
  obtain ⟨-, a, -, b⟩ := (l.extInProof_8 g r).1 T hT
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (l.extInProof_8 g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) (ssImpl T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, c3Impl, ofNatCond⟩
theorem pullEqMorGt (l : submoduleFrame) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    pull D T ∈ detEqUniv g r' ∧ rankLeMinpoly (pull D T) = rankLeMinpoly T ∧ morGt (pull D T) = morGt T * matrixInProof_4 D ∧
      ssImpl (pull D T) = (matrixInProof_12 (matrixInProof_4 D))ᵀ * ssImpl T * matrixInProof_12 (matrixInProof_4 D) := by
  have a : (ssImpl T)ᵀ = ssImpl T := ((l.extInProof_8 g r).1 T hT).2.1
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (l.extInProof_8 g r').2.1 (rankLeMinpoly T) hT.2 (morGt T * matrixInProof_4 D) ((matrixInProof_12 (matrixInProof_4 D))ᵀ * ssImpl T * matrixInProof_12 (matrixInProof_4 D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, c3Impl, ofNatCond⟩
theorem supIdentityEqInlIdentity (l : submoduleFrame) (b1Impl : B1Impl) {n M : ℕ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (w : Fin n → ℂ) {o : Ox (r + n)}
    {o₁ : Ox r} (h : ∀ i, inlIdentity o (Fin.castAdd n i) = inlIdentity o₁ i) (c : toLexInProof g M) : co M (supIdentity T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((inlIdentity o (Fin.natAdd r j) : ℂ) * (w j * inlIdentity o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := pullEqMorGt l (finrankStrictBound r n) hT
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := distBoundEqMorGt l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [supIdentity, (((b1Impl g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((b1Impl g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, c3Impl, ofNatCond, p2, p3Impl, primrecGtPair,
    ← mulVec_mulVec, castAddIdentity_10 (matrixEqCastAdd n), add_mulVec, dotProduct_add, mulEqCastAdd (matrixEqCastAdd_2 n), add_div, addEqMul_22, ← sumEqProd_17, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem normalizerBound (l : submoduleFrame) (𝔢 : Sub r) {A : matrixSymplecticGroup (g + r) ℚ} (h : LowLieCondition A) : A ∈ (detNeAlgebraMap g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.extInProof_7 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔢 y).1 hy
  refine ((l.extInProof_7 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.extInProof_7 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [SubringIsHomogeneousOneData])]
  simp [bkImpl]
theorem matrixBound_15 {𝔲 subInProof_188 : Sub r} (h : 𝔲 ≤ subInProof_188) : detNeAlgebraMap g 𝔲 ≤ detNeAlgebraMap g subInProof_188 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem lieSubalgebraLieSpanMonoLe {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 lieInProof_138 : Lie (g + r)} (h : 𝔩 ≤ lieInProof_138) : natDegreeNeEval_2 D 𝔩 ≤ natDegreeNeEval_2 D lieInProof_138 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem linearIndependentGt_7 {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [sumEqProd_17, mulEqPow_14, hw] at e2
    have e3Impl : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have e4 := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) e3Impl
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at e4
    rw [Finset.prod_eq_zero hi (by simp; omega)] at e4
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) e4.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem submoduleLeSum (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {n : ℕ} {X' : Pt (g + r)} (hX : X' ∈ detEqUniv g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → subalgebraInProof_3 r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • matrixInProof_12 (matrixInProof_4 (E j))).IsSymm) :
    ∃ k, detNeAlgebraMap g (Submodule.span ℚ (Set.range E)) ≤ lieInProof_2 𝔲 (X' + distBound_6 g (∑ j, w k j • matrixInProof_12 (matrixInProof_4 (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => ssImpl X' p.1 p.2) ∪
    Set.range fun p : idealMvPowerSeries_2 g × Fin r => (morGt X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := distBoundEqMorGt l hX (hs k)
    have hk := hn k
    generalize X' + distBound_6 g (∑ j, w k j • matrixInProof_12 (matrixInProof_4 (E j))) = X at c1 c2 c3Impl ofNatCond hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.extInProof_23 g r X c1).1
    have natDegreeEqEval : mapMatrixIdentity_2 (mulMembership 1 v₀ s₀) := (((l.extInProof_10 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.extInProof_20 g r _ natDegreeEqEval
    have m1 := ((l.extInProof_9 g r X c1).2.2.2 _ natDegreeEqEval).1
    have A1 := (((l.extInProof_3 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have w1Impl : submatrixIdentity_2 g r ∈ lieInProof_2 𝔲 (castToBlocks (mulMembership 1 v₀ s₀) X) := (le_sup_left : _ ≤ lieInProof_2 𝔲 _) hw₀
    obtain ⟨triImpl, le, eq, -⟩ := (l.extInProof_23 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ w1Impl)
    have smImpl := (((l.extInProof_23 g r _ m1).2.1 _ _ _ triImpl).1.1 (eq w1Impl ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ subInProof_7 (lieInProof_2 𝔲 (castToBlocks (mulMembership 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.extInProof_7 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : Pt r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have hSingleIdentity_10 : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have hSubalgebraCast : ∀ S : subalgebraInProof_3 r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [hSingleIdentity_10, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have aevalIff_2 : ∀ S : subalgebraInProof_3 r ℚ, matrixInProof_12 (matrixInProof_4 S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [matrixInProof_12, matrixInProof_4]
    have z : Λ (ssImpl (castToBlocks (mulMembership 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ smImpl
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [hSubalgebraCast, this]
    obtain ⟨x1, x2Impl, -⟩ := (l.extInProof_8 g r).1 X c1
    have powBoundInProof_2 := ((l.extInProof_8 g r).2.1 (rankLeMinpoly X) c1.2 (morGt X) (ssImpl X) x2Impl).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have hBLeMax : toR (1 : matrixSymplecticGroup g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.coeffX g).2.2.1 _).1, hBLeMax, Matrix.one_mul] at powBoundInProof_2
    have subIsSymm : (matrixInProof_12 (matrixInProof_4 s₀ + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (morGt X))).IsSymm :=
      ((hs₀.map _).add ((((l.extInProof_7 g r).1 ℝ 0 0 0 0 0 (matrixInProof_4 v₀) (morGt X) 0 0).2.2.2.1).smul _)).map _
    rw [powBoundInProof_2, ((l.extInProof_8 g r).2.1 (rankLeMinpoly X) c1.2 _ _ (x2Impl.add subIsSymm)).2.2.2.1, ofNatCond, c3Impl, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (ssImpl X') + Λ (matrixInProof_12 (matrixInProof_4 s₀ + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (morGt X')))) := by
      simp only [map_smul, aevalIff_2, hSubalgebraCast, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have hvImpl : ∀ (q : ℚ) i b, ((q : ℂ) * (morGt X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have hJImpl : J (Fin g) ℝ = matrixInProof_4 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [matrixInProof_4, J, one_apply, apply_ite]
    rw [e, hSingleIdentity_10, hSingleIdentity_10]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : matrixInProof_12 (matrixInProof_4 s₀ + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (morGt X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (morGt X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (morGt X' j b : ℂ)) := by
      simp only [matrixInProof_12, bkImpl, hJImpl, matrixInProof_4, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => hvImpl _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => hvImpl _ _ _))
  choose β b1Impl b2Impl using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b1Impl k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 b2Impl)
  exact not_finite ℕ
end OptimalSubvarieties
