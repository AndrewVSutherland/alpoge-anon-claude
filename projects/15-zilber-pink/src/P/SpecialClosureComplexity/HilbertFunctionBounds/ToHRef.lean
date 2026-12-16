import P.SpecialClosureComplexity.HilbertFunctionBounds.RelIndexQuotientGroup

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaximalTowTheory
open MvPolynomial hiding funext
open SiegelModularVarieties.F MulLtMulOfLtOfLeAscFactorialEqTheory subgroupInProof
open idealMvPowerSeries_3 (intermediateFieldGt injectiveDegree ev mBound_4)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : subgroupInProof G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem mulEqZeroOfRightMono {τ : Type} {s s' : A → τ → ℂ} (h : MvPolynomialIsHomogeneousCondition_19 W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : MvPolynomialIsHomogeneousCondition_19 W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (BallDifferentiableOnCondition.aevalEqPolynomial_2 p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def CardMonoCondition (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, MvPolynomialIsHomogeneousCondition_19 W fun y => z y ∘ I
theorem CardMonoCondition.mono (h : CardMonoCondition z W n) (l : W ⊆ W') : CardMonoCondition z W' n := h.imp fun _ p => mulEqZeroOfRightMono p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem valuationStrictBound (l : g ∈ T.addSubgroupInProof r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ rangeLeStar (T.Γ a) Y) : ∀ x ∈ rangeLeStar (T.Γ b) B, g • x ∈ rangeLeStar (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using mulMemMulSmulMem (T.cjImpl r a b e g l γ p) (h x m)
theorem existsSubgroup_8 (s : T.submoduleResidueField a W) (l : B ⊆ W) (valuationLePow : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.addSubgroupInProof r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ rangeLeStar (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ rangeLeStar (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ wInclusion_6 s (valuationStrictBound (valuationLePow α p) le_rfl (fun x q => bInclusion (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (valuationLePow _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem logHeightLeFinrank_3 {H : Subgroup G} (finsuppStrictBound : 0 < w) (differentiableOnIdentity : a ≤ b) (bN : b ≤ N) (s : T.submoduleInProof_32 N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ rangeLeStar (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, heightLeFinrank_4 (T.F a (K + w * C)) B m →
      heightLeFinrank_4 (T.F b K) (rangeLeStar (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, addBound⟩ := submoduleZModEqAlg (T.relIndexNeZero (T.hAddSubgroupMembership a) b)
  have cbImpl := (mulMembership_32 bN s.1).1
  obtain ⟨y, y1Impl, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.detNeAlgebraMap (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ rangeLeStar (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact closedMembership_2 (T.hAddSubgroupMembership a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN cbImpl)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := matrixIdentity_10 (T.detNeAlgebraMap (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ rangeLeStar (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact closedMembership_2 (T.hAddSubgroupMembership a _ (inv_mem (r1 _))) le_rfl cbImpl)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (wSubsetX_3 s.1 y1Impl), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (iEqJ_11 (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (addBound _ _ u)) (wSubsetX_3 s.1 y1Impl)) w finsuppStrictBound
  refine ⟨C, fun K m u => actInProof (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (cardLeRelIndex
    (T.relIndexNeZero (H := T.Γ a ⊓ H) (fun g p => T.hAddSubgroupMembership a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (addBound _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := BallDifferentiableOnCondition.sumDistinct_2 u _ (fun i t => trace r1 r2 addBound ((T.minpolyIdentity b).grImpl.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have pairIdentity := gramEqDet (T.minpolyIdentity b).grImpl hf c
  have := vandermondeGtDet (T.minpolyIdentity N).grImpl (mulEqZeroImp (T.minpolyIdentity N) s) (fun i j : {q // σ q ∈ H} => idealMemSubmodule (T.hAddSubgroupMembership a _ (r1 j)) bN (x i).1)
    (fun j => idealMemSubmodule (T.hAddSubgroupMembership a _ (r1 j)) bN pairIdentity) y1Impl (fun i j => (idealEqZero_2 (wSubsetX_3 s.1 y1Impl)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [idealInProof, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, bInclusion (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [idealInProof, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (pairIdentity.2 _ t _ (T.mem (σ q) y (wSubsetX_3 s.1 m))).trans (mul_eq_zero_of_right _
    ((idealEqZero_2 (wSubsetX_3 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure SubgroupIntSubmoduleMatrixToHData (T : subgroupInProof G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  finsuppStrictBound : 0 < w
  isHomogeneousIdentity : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), PolynomialMvPolynomialCondition_27 T.Ω k f z
  existsGenAlgebraicIndependentIff : SubmoduleCompletionCondition_9
  k1Impl : submoduleMatrix_9
  k2Impl : ModelClosedConditionCondition_2
variable (Z : SubgroupIntSubmoduleMatrixToHData T z w)
include Z
theorem addIff_53 (s : T.submoduleInProof_32 a W) : n ≤ T.zilberPinkConjectureEqToL a W ↔ CardMonoCondition z W (n + 1) := by
  have M := T.minpolyIdentity a
  refine (iffDim Z.k1Impl Z.k2Impl T.kroneckerMapEqTrace M.minpolyIdentity.1 s n).trans ⟨fun ⟨I, p⟩ => Z.existsGenAlgebraicIndependentIff _ _ _ _ _ _ _ _ _ M.grImpl (mulEqZeroImp M s) M.minpolyIdentity.2.1 Z.finsuppStrictBound (fun _ => M.minpolyIdentity.2.2 _)
    (fun i => fMembership_6 a.zero_le (Z.isHomogeneousIdentity i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (wSubsetX_3 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.existsGenAlgebraicIndependentIff _ _ _ _ _ _ _ _ _ M.grImpl (mulEqZeroImp M s) Z.finsuppStrictBound M.minpolyIdentity.2.1 (fun _ => fMembership_6 a.zero_le (Z.isHomogeneousIdentity _)) M.minpolyIdentity.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (wSubsetX_3 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem impAnti (l : B ⊆ T.Ω) (h : CardMonoCondition z (rangeLeStar (T.Γ a) B) n) : CardMonoCondition z B n := h.imp fun I p => mulEqZeroOfRightMono p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.isHomogeneousIdentity _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem idealGt (s : T.submoduleInProof_32 N B) (l : g ∈ T.addSubgroupInProof r) (e : 2 * r ≤ N) (h : CardMonoCondition z B n) : CardMonoCondition (fun y i => T.idealInProof g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.existsGenAlgebraicIndependentIff _ _ _ _ _ _ _ _ _ (T.minpolyIdentity N).grImpl (mulEqZeroImp (T.minpolyIdentity N) s) Z.finsuppStrictBound Z.finsuppStrictBound (fun _ => fMembership_6 N.zero_le (Z.isHomogeneousIdentity _))
    (fun i => idealMemSubmodule l (by omega) (Z.isHomogeneousIdentity i)) p fun f q => (Z.int _ _ _ (idealMemSubmodule (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := wSubsetX_3 s.1 m
  have j0Impl := pow_ne_zero w (T.castGtDistinct g g y o).1
  have j1Impl : T.J 1 y = 1 := by simpa [(T.castGtDistinct 1 1 y o).1] using (T.castGtDistinct 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [idealEqCastGt o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.idealInProof g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ j0Impl).symm, show T.idealInProof 1 (w * w) f y = f y by simp [idealInProof, j1Impl]] at v
  exact (mul_eq_zero.1 ((BallDifferentiableOnCondition.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ j0Impl)
theorem finitePlaceLeInfinitePlace {H : Subgroup G} {β : G} {r' : ℕ} (s : T.submoduleInProof_32 N B) (l : ∀ h ∈ H, h ∈ T.addSubgroupInProof r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.addSubgroupInProof r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : CardMonoCondition z B (e + 1)) :
    ∃ C, ∀ k, hgeImpl (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, addBound⟩ := submoduleZModEqAlg (T.relIndexNeZero (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := idealGt Z s l' (by omega) rk
  obtain ⟨y, y1Impl⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := matrixIdentity_10 (T.kroneckerMapEqTrace _ _ _ _ _ (T.minpolyIdentity b).minpolyIdentity.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (wSubsetX_3 s.1 y1Impl), id⟩)
    (iEqJ_11 (fun q => (l _ (r1 q)).2.1) (T.cjImpl r' 0 b (by omega) β l') addBound (wSubsetX_3 s.1 y1Impl)) w Z.finsuppStrictBound
  have smImpl := fun i => idealMemSubmodule (b := b) l' (by omega) (Z.isHomogeneousIdentity (I i))
  refine ⟨C, fun k => injectiveDegree (T.minpolyIdentity b).grImpl smImpl (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (vandermondeGtDet (T.minpolyIdentity N).grImpl (mulEqZeroImp (T.minpolyIdentity N) s) (fun j i => idealMemSubmodule (l _ (r1 j)).1 e2 (x i).1) (fun i => fMembership_6 (by omega) (idealMvPowerSeries_3.zModIff (T.minpolyIdentity b).grImpl smImpl (h i)))
      y1Impl (fun j i => ((idealEqZero_2 (wSubsetX_3 s.1 y1Impl)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := wSubsetX_3 s.1 m
  have j0Impl := (T.castGtDistinct β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [j0Impl])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.idealInProof β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.idealInProof β w (z · (I i)) y from
    funext fun i => idealIdentity_23 (Z.isHomogeneousIdentity _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (BallDifferentiableOnCondition.aevalEqPolynomial_2 (h i) _ _)).symm
  rw [idealInProof, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ j0Impl), mul_comm]; rfl
def Bd (T : subgroupInProof G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.submoduleInProof_32 N B → B ⊆ W → W ⊆ rangeLeStar (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.addSubgroupInProof r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.addSubgroupInProof r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.addSubgroupInProof c) {S : Finset G}
  (hS : ∀ g ∈ T.addSubgroupInProof c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem comapDistinct (s : T.submoduleInProof_32 a W) (s0 : T.submoduleInProof_32 N B) (matrixInProof_63 : a ≤ N) (l : B ⊆ W) (l' : W ⊆ rangeLeStar (T.Γ a) B) (valuationLePow : Bd T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : CardMonoCondition z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, hgeImpl (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.hAddSubgroupMembership 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => injectiveDegree (T.minpolyIdentity a).grImpl (fun i => fMembership_6 a.zero_le (Z.isHomogeneousIdentity (I i))) (g := fun _ _ => 1) (fun _ => (T.minpolyIdentity a).grImpl.coeffEqSupport 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, valuationLePow⟩ := valuationLePow
  obtain ⟨B₁, s1, p1, q1Impl⟩ := tow (b := N + 4 * r) s0 (by omega) (impMvPolynomial (by omega) s0.1) bInclusion
  have w1Impl : W ⊆ rangeLeStar (T.Γ a) B₁ := l'.trans (subgroupSubfieldSubset le_rfl (q1Impl.trans (subgroupSubfieldSubset (T.anti matrixInProof_63) bInclusion)))
  have submoduleInProof_19 := fun α => valuationLePow α _ _ (by omega) s1 (p1.trans l) w1Impl
  obtain ⟨H, h1, h2⟩ := existsSubgroup_8 s.1 (p1.trans l) submoduleInProof_19
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => submoduleInProof_19 h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, hJImpl⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, q2Impl⟩ := tow (b := J + 2 * r) s1 (by omega) (impMvPolynomial (by omega) s1.1) bInclusion
  have w2Impl : W ⊆ rangeLeStar (T.Γ a) B₂ := w1Impl.trans (subgroupSubfieldSubset le_rfl (q2Impl.trans (subgroupSubfieldSubset (T.anti (by omega)) bInclusion)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.addSubgroupInProof r₀, (∀ x ∈ B₂, δ • x ∈ rangeLeStar (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    valuationStrictBound p (by omega) (fun x m => subgroupSubfieldSubset (T.anti (by omega)) (p2.trans bInclusion) (q x m)) x (q2Impl m)
  have hToHIdentity : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.hAddSubgroupMembership _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have lab_2 : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) hToHIdentity
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ rangeLeStar (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (mulMembership_32 (a := a) (by omega) (mulMembership_32 (by omega) s2.1).1).2 _ r α _ s2 (submoduleInProof_19 α p) le_rfl fun x m =>
      subgroupSubfieldSubset le_rfl (bInclusion.trans bInclusion) (w2Impl (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.hAddSubgroupMembership _ _ u) _ (submoduleInProof_19 α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := finitePlaceLeInfinitePlace Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := rangeLeStar (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨submoduleInProof_19 h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using mulMemMulSmulMem (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (subgroupSubfieldSubset lab_2 bInclusion (t x q))⟩)
    l' (by omega) le_rfl (impAnti Z (wSubsetX_3 s2.1) (rk.mono w2Impl))
  obtain ⟨C₂, up⟩ := logHeightLeFinrank_3 (a := a) Z.finsuppStrictBound (by omega) (by omega) s2 hToHIdentity fun δ p => toH 0 r.zero_le δ (T.hAddSubgroupMembership _ _ p)
  have i0 := T.relIndexNeZero (fun h m => submoduleInProof_19 h (h2 h m)) J
  have i1Impl := Subgroup.relIndex_mul_relIndex _ _ H lab_2 inf_le_right
  have i2Impl := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.cjImpl r' 0 J (by omega) β l') hToHIdentity) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have i3Impl := cardLeRelIndex (right_ne_zero_of_mul (i1Impl ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have i4Impl := (indexDistinct_2 (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at i2Impl
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← valuationIffComap, ← add_assoc, mul_add, mul_add] at n
  have powBoundInProof_12 := mBound_4 (lo k) (up _ m (actInProof n le_rfl (p2.trans (p1.trans l))))
  have powDivisibility := Nat.pos_of_ne_zero (left_ne_zero_of_mul (i1Impl ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self powDivisibility) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans i3Impl)).trans_eq (i1Impl.trans i2Impl.symm)).trans (Nat.mul_le_mul_left _ i4Impl))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ powBoundInProof_12)
theorem maxIdentity {Y : Set A} {δ n : ℕ} {x : A} (c : T.submoduleResidueField a Y) (s' : T.submoduleInProof_32 N B) (m' : x ∈ B) (matrixInProof_63 : a + 2 * r ≤ N) (rk : CardMonoCondition z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.zilberPinkConjectureEqToL a i = e ∧ Maximal (fun W => T.submoduleInProof_32 a W ∧ W ⊆ Y) i) ∧
      ∀ k, hgeImpl (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (valuationLePow : ∀ (α : G) W, T.submoduleInProof_32 a W → α • x ∈ W → W ⊆ Y → Bd T a W ∧ ¬ CardMonoCondition z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.addSubgroupInProof r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 matrixInProof_63 s' (hα j).2
  have c3Impl := fun j => valuationLePow _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have ofNatCond : ∀ j, C j ⊆ rangeLeStar (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.zilberPinkConjectureEqToL a (C j) = e := fun j => by
    have o := submoduleMembership_86 s' (hα j).1 matrixInProof_63
    obtain ⟨I, p⟩ := idealGt Z s' (hα j).1 (by omega) rk
    have u := (addIff_53 Z o).2 ⟨I, mulEqZeroOfRightMono p fun x q => ⟨α j • x, bInclusion (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.zilberPinkConjectureEqToL a (C j) ≤ e := not_lt.1 fun q => (c3Impl j).2 ((addIff_53 Z (c1 j).1.1).1 q)
    have l : rangeLeStar (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (subgroupSubfieldSubset le_rfl fun x q => bInclusion (by simpa using c2 j _ q)) (wInclusion_6 (c1 j).1.1.1)
    have : rangeLeStar (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.kroneckerMapEqTrace _ _ _ _ _ (T.minpolyIdentity _).minpolyIdentity.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K k1Impl k2Impl using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, hgeImpl (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, t3Impl⟩ := tow (c1 j).1.1 (by omega) (closedMembership_2 (T.inv _ _ (hα j).1) le_rfl s'.1) (ofNatCond j).1
    exact comapDistinct Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) t3Impl (c3Impl j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((addIff_53 Z (c1 j).1.1).1 (ofNatCond j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (k1Impl R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, k2Impl _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(ofNatCond j).2, c1 j⟩
theorem jEqCard (elimInProof_5 : CutOutInWeightRowCondition) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.submoduleInProof_32 a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, hgeImpl (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → matrixInProof_16 (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.submoduleInProof_32 a T.Ω ∧ T.zilberPinkConjectureEqToL a T.Ω = d ∧ matrixInProof_16 (T.F a) T.Ω d (Δ a)) (finsuppAntidiagIffDegree : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.addSubgroupInProof (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (pairIdentity : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (valuationBound_4 : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (valuationLePow : ∀ (α : G) a W, T.submoduleInProof_32 a W → α • y ∈ W → W ≠ T.Ω → Bd T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨ZsImpl, hZImpl⟩ : ∃ ZsImpl : ℕ → Set A, ∀ i, ZsImpl i = {x ∈ T.Ω | ∀ g ∈ (T.idealInProof · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have idealEqTop : ∀ i x, x ∈ ZsImpl i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [hZImpl]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => idealEqZero_2 m)
  have tm : ∀ i, (T.idealInProof · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact idealMemSubmodule (ln i α p) (by omega) hf
  have zc : ∀ i, T.submoduleResidueField (2 * ℓ i) (ZsImpl i) := fun i => closedIffMvPolynomial.2 ⟨fun x m => ((idealEqTop i x).1 m).1, fun x m n => by_contra fun c =>
    n ((hZImpl i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((hZImpl i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.submoduleInProof_32 N W ∧ α • y ∈ W ∧ W ⊆ ZsImpl i ∧ CardMonoCondition z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have mvPolynomialInProof_20 : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((addIff_53 Z (top 0).1).2 (rk.mono (wSubsetX_3 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.kroneckerMapEqTrace _ _ _ _ _ (T.minpolyIdentity _).minpolyIdentity.1).1).2.1 _ (zc _)).2.subset ((idealEqTop _ y).2 ⟨hy, valuationBound_4⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (addIff_53 Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (mvPolynomialInProof_20 _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, l2Impl⟩ := submoduleMembership_109 (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, t3Impl⟩ := top (2 * ℓ i)
  have b1Impl := elimInProof_5 _ _ _ _ _ _ _ (T.minpolyIdentity (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at t3Impl) (tm i) v0 Z.finsuppStrictBound
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, fMembership_6 (Nat.zero_le _) (Z.isHomogeneousIdentity j), u⟩
  rw [← hZImpl, show dim _ _ T.Ω = d from t2] at b1Impl
  refine ⟨i, id, fun n α hα => maxIdentity Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (impAnti Z (wSubsetX_3 s'.1) (rk.mono l2Impl))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) b1Impl).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (mvPolynomialInProof_20 _ _ p1)) (Nat.pow_le_pow_right (by omega) (mvPolynomialInProof_20 _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (idealEqTop i _).2 ⟨T.mem _ _ (wSubsetX_3 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨valuationLePow _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, x2Impl⟩ := pairIdentity
    exact x2Impl (by simpa using ((idealEqTop i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((idealEqTop _ x).1 (l (l1 q))).2 _ (mul_mem (finsuppAntidiagIffDegree i.le_succ u) (hα j))
end PureShimura.SpecialClosureComplexity.MaximalTowTheory
