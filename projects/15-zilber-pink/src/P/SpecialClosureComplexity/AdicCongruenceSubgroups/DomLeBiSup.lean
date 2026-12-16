import P.SpecialClosureComplexity.AdicCongruenceSubgroups.CenterInvariant
import P.SpecialClosureComplexity.AdicRootDecompositions.OnePointReplace2

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix genSubgroupEquiv CoeffConstantZeroCondition
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq matrixMapNegEq)

theorem comapDistinct {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K} {a h x y : MatrixMvPolynomialCondition n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : FlipCondition n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (MatrixMvPolynomialCondition n K)}
theorem comapMulVecLinMem (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  castDiv ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [mulVecDotProductEq]
    exact neg_mem (castDiv ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => yMembership_2 (by omega) (WeilRestrictionEmbeddings.submoduleMembership_16 q p)) p)) q
theorem lieLeNorm (g : GL (Fin n) K) (y : MatrixMvPolynomialCondition n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem idealInProof_6 (g : GL (Fin n) K) (y : MatrixMvPolynomialCondition n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := lieLeNorm g⁻¹ y
theorem evalGtIdentity (g u : GL (Fin n) K) (y : MatrixMvPolynomialCondition n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem iffInvMemComapBound (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [lieLeNorm] using WeilRestrictionEmbeddings.mulVecMulVecMulVecSmulMem_3 ((WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 (inv_mem m)).1 _) p, WeilRestrictionEmbeddings.mulVecMulVecMulVecSmulMem_3 ((WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 m).1 h)⟩
theorem iffComapBoundInvMem (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [lieLeNorm] using comapBound_2 ((WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 (inv_mem m)).1 _) p, comapBound_2 ((WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 m).1 h)⟩
theorem topUniqueIdeal (m : g ∈ G L K) (z : Zd L c h) : Zd L c (g.1 *ᵥ h) := top_unique fun y _ => idealInProof_6 g y ▸
  WeilRestrictionEmbeddings.iccISupSubtypeEq z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((iffInvMemComapBound m).2 p)) _
theorem topUniqueIcc (z : Zd L c h) : Zd L c (-h) := top_unique fun y _ => WeilRestrictionEmbeddings.iccISupSubtypeEq z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (addLeN.2 (by rw [matrixMapNegEq, neg_mulVec, addLeN.1 p, Int.cast_neg, neg_smul]))) y
theorem subringInProof_148 (p : 0 ≤ r) (m : g ∈ mvPolynomialInProof_23 L v r) {s : ℝ} (q : 0 ≤ s) (w : subringInProof v s x) : subringInProof v s (g.1 *ᵥ x) ∧ subringInProof v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, prodEqMul⟩ := (IndexIInfLeIndexIInfNeZeroTheory.mvPolynomialIffMatrix_2 p).1 m
  refine ⟨one_mul s ▸ m1.1.inlIdentity w one_pos.le q, ?_⟩
  have := (IndexIInfLeIndexIInfNeZeroTheory.matrixInProof_212 prodEqMul).inlIdentity w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def subgroupInProof_42 (L : LieLattice n) (V : Submodule K (MatrixMvPolynomialCondition n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem b1Impl (ok : SubringLamCondition L v c b) : 1 ≤ b ∧ (isKillingDistinct L K).det ≠ 0 ∧ ∀ k, SubringLamCondition L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (isKillingDistinct L K).det)
  have : v.ν ((2 * c).factorial * (isKillingDistinct L K).det) ≤ 1 := WeilRestrictionEmbeddings.natAbsIsNonarchimedean ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem prodInductionUnitsMem (p : subfieldInProof_2 L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [evalGtIdentity]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact comapMulVecLinMem (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem commuteInProof_11 (zilberPinkConjectureEqToL : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ subgroupInProof_42 L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← idealInProof_6 g y, iffInvMemComapBound s.1] at q
  have := addLeN.1 ((iffInvMemComapBound s.1).2 (zilberPinkConjectureEqToL (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [idealInProof_6, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def MvPolynomialSubgroupCondition_13 (u u' : GL (Fin n) K) : Prop := u ∈ mvPolynomialInProof_23 L v r ∧ u * u' ∈ subgroupInProof_42 L V ∧ ∀ m ∈ subgroupInProof_42 L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem grpOverEqSpan (zilberPinkConjectureEqToL : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : subfieldInProof_2 L v c V (-a) b u) (p' : subfieldInProof_2 L v c V (-a) b u⁻¹) (s : g ∈ subgroupInProof_42 L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← idealInProof_6 g y, ← f, iffComapBoundInvMem s.1] at q
    rw [← idealInProof_6 g y, iffComapBoundInvMem s.1]
    exact zilberPinkConjectureEqToL _ (s.2.2 y p) q
  rw [evalGtIdentity, ← iffComapBoundInvMem (y := y) s.1]
  exact ⟨fun w => by simpa only [lieLeNorm] using prodInductionUnitsMem p' q _ w, prodInductionUnitsMem p q _⟩
theorem rel (fin : SubringCondition_3) (d : (isKillingDistinct L K).det ≠ 0) (tendstoGtAtTop : 0 < r) (z : Zd L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (zilberPinkConjectureEqToL : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ mvPolynomialInProof_23 L v 1) (sV : 𝒜 ≤ subgroupInProof_42 L V)
    (Q : ∀ g : 𝒜, ∃ u u', MvPolynomialSubgroupCondition_13 L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (intermediateFieldAlgebraicClosure L v h r).relIndex 𝒜 ≠ 0 ∧ (intermediateFieldAlgebraicClosure L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ subgroupInProof_42 L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [evalGtIdentity, q, lieLeNorm]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → matrixInProof_25 v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := subringInProof_148 tendstoGtAtTop.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (subringInProof_148 one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (subringInProof_148 (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← evalGtIdentity, ← evalGtIdentity, ← evalGtIdentity, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos tendstoGtAtTop, evalGtIdentity, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine comapDistinct _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨topUniqueIdeal (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine commuteInProof_11 zilberPinkConjectureEqToL (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((iffInvMemComapBound (s g').1.1).2 ha)

theorem mNePolynomial (p1 : MvPolynomialLinearMapCondition) (dom : IsAlgClosedDenCondition) (un : MvPolynomialSubringCondition_4) (fin : SubringCondition_3) (genIdentity : ExpLieCondition) (xIdentity_6 : MvPolynomialSubgroupCondition_2) (idealSpan_3 : ContinuousFderivCondition) : MvPolynomialTotalDegreeCondition_3 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, genIdentity⟩ := genIdentity n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, genIdentity⟩ := genIdentity c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, xIdentity_6⟩ := xIdentity_6 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨b0Impl, d, ok⟩ := b1Impl pd.ok.1
  have finrankEqSubmodule : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ b0Impl
  obtain ⟨a, r, sp, tendstoGtAtTop, rc, ⟨a', hLamEqHa, Q⟩, FixMemMvPolynomialSymplecticGroup⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((finrankEqSubmodule (Nat.le_add_left _ _)).trans_lt l)
  have la := subringInProof_39 ((genIdentity L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (finrankEqSubmodule (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace xIdentity_6 := (xIdentity_6 n L K v b pd.ok.1).1
  have smImpl := pd.psImpl.1.1
  obtain ⟨h, x, E, F, B, evalEqSuccAbove, zilberPinkConjectureEqToL⟩ := dom c (by omega) L K T R e μ a d smImpl pd.psImpl.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (idealSpan_3 n n' L L' K T' R' e e' ψ d (b1Impl pd.ok.2).2.1 pd.psImpl.1 pd.psImpl.2.2).2.2
  replace hy : filterInProof_5 R' e := ⟨smImpl, pd.psImpl.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 genIdentity dom
  have rangeIff_2 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, smImpl.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (rangeIff_2 _).2 (colIdentity smImpl ((rangeIff_2 x).1 p) ((rangeIff_2 y).1 q))
  have zMod_34 := (rangeIff_2 a).2 sp.2.2.1
  have hV := (rangeIff_2 h).2 evalEqSuccAbove.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have ackBound_4 : 0 < ρ := by rw [hρ]; positivity
  have realInProof_96 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have realInProof_37 : ρ ≤ 1 := by
    by_contra! w
    exact (realInProof_96.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (zilberPinkConjectureEqToL 0 y q ((rangeIff_2 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (rangeIff_2 y).1 p ▸ castDiv ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (zilberPinkConjectureEqToL k _ (WeilRestrictionEmbeddings.mulVecMulVecMulVecSmulMem_3 (smImpl.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, smImpl.1])).2 (by omega)) q
  have key : ∀ u u', subfieldInProof_2 L v c V a r u → subfieldInProof_2 L v c V (-a) (b ^ C₁) u' → MvPolynomialSubgroupCondition_13 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub zMod_34 tendstoGtAtTop.le ((le_mul_of_one_le_left tendstoGtAtTop.le (one_le_pow₀ (one_le_pow₀ b0Impl))).trans
      (hρ.ge.trans (realInProof_37.trans (one_le_pow₀ b0Impl))))).2
    have U' := (un (-a) _ (topUniqueIcc sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem zMod_34) (by positivity)
      (finrankEqSubmodule (k := C₁) (by omega))).2
    have w : ∀ u, subfieldInProof_2 L v c V a r u → matrixInProof_25 v 1 u.1 := fun u p => by
      simpa using (valGtBound (U u p).2.1 (hρ.ge.trans realInProof_37)).add matrixMatrix_2
    exact ⟨(IndexIInfLeIndexIInfNeZeroTheory.mvPolynomialIffMatrix_2 ackBound_4.le).2 ⟨xIdentity_6 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨xIdentity_6 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨xIdentity_6 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => grpOverEqSpan d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨k1Impl, k2Impl, k3⟩ := key u u' p p'
  replace k3 := k3 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at k3
  have submoduleGt_4 := (rangeIff_2 _).1 (k2Impl.2.1 h hV)
  have k4 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← idealInProof_6 u' y, ← evalGtIdentity, iffComapBoundInvMem k2Impl.1, k3]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨evalEqSuccAbove.ty, evalEqSuccAbove.mem, zModIff R' T' (R'.dec _).1 fun k o => (o ?_).elim, submoduleGt_4,
    fun z => evalEqSuccAbove.w.2.2.1 (by rw [← lieLeNorm (u * u') h, z, mulVec_zero]), topUniqueIdeal k2Impl.1 evalEqSuccAbove.w.2.2.2⟩, ackBound_4, realInProof_96, fun i =>
    ⟨fun y m s p q => ⟨_, (k4 i _).1 ((idealInProof_6 u y).symm ▸ m), subringInProof_148 ackBound_4.le (inv_mem k1Impl) p q⟩,
      fun y m s p q => ⟨_, (k4 i y).2 m, subringInProof_148 ackBound_4.le k1Impl p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.rtImpl submoduleGt_4 o
    have := primrecEqAdd R' (gam_2 R' k) k ((u * u').1 *ᵥ h)
    rw [mulVecDotProductEq, commuteInProof_11 (y := R'.c k) d0 k2Impl ((rangeIff_2 _).2 (colIdentity smImpl w (hy.valuationSubringInProof_2 k w).1)) (finsuppStrictBound R' hLamEqHa (gam_2 R' k)), neg_zero, mulVec_zero, starIdentity, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (rangeIff_2 _).2 (by
    rw [mulVec_mulVec, WeilRestrictionEmbeddings.mulIff_3.1 (is.1 m).2, ← mulVec_mulVec, (rangeIff_2 y).1 p])
  exact rel fin d ackBound_4 evalEqSuccAbove.w.2.2.2 hV (finsuppStrictBound R sp.1 evalEqSuccAbove.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := FixMemMvPolynomialSymplecticGroup 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
