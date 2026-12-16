import P.PadicFrobeniusMethod.SenTheory.DerivationRatFunc

set_option autoImplicit false
noncomputable section
namespace PureShimura.SenOperators.PrimeValuationSubringCondition_3
open PadicPlaces Finset IsPrimeMvPolynomialCondition
variable {p : ℕ} [Fact p.Prime] {u u' : mvPolynomialInProof_6 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem valuationLtOne_5 (F : ℕ → Subfield ℂ) (finsuppAntidiagIffDegree : Monotone F) (al : ∀ j (x : ℂ), IsAlgebraic (F j) x) [Algebra.IsAlgebraic ↥(⨆ j, F j) ℂ]
    (b : Finset ℂ) : ∀ᶠ j in Filter.atTop, ∀ z ∈ Subfield.closure (F j ∪ b : Set ℂ), z ∈ ⨆ j, F j → z ∈ F j := by
  have q : ∀ c : ↥(⨆ j, F j), ∀ᶠ j in Filter.atTop, c.1 ∈ F j := fun c =>
    ((Subfield.mem_iSup_of_directed finsuppAntidiagIffDegree.directed_le).1 c.2).elim fun i h => (Filter.eventually_ge_atTop i).mono fun j l => finsuppAntidiagIffDegree l h
  have le := le_iSup F
  generalize ⨆ j, F j = K at *
  let L := IntermediateField.adjoin K (b : Set ℂ)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let v := Module.finBasis K L
  have q' : ∀ z : L, ∀ᶠ j in Filter.atTop, ∀ i, (v.repr z i).1 ∈ F j := fun z => Filter.eventually_all.2 fun i => q _
  filter_upwards [q' 1, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => q' (v i * v k),
    Filter.eventually_all.2 fun x : b => q' ⟨x, IntermediateField.subset_adjoin _ _ x.2⟩] with j h1 h2 h3 z m m'
  let A : Subalgebra (F j) ℂ :=
    { carrier := {z | ∃ y : L, y.1 = z ∧ ∀ i, (v.repr y i).1 ∈ F j}
      add_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y + y', a ▸ a' ▸ rfl, fun i => by rw [map_add]; exact add_mem (c i) (c' i)⟩
      mul_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y * y', a ▸ a' ▸ rfl, fun l => by
        rw [← v.sum_repr y, ← v.sum_repr y', sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
          AddSubmonoidClass.coe_finset_sum]
        exact sum_mem fun i _ => sum_mem fun k _ => mul_mem (mul_mem (c i) (c' k)) (h2 i k l)⟩
      algebraMap_mem' := fun c => ⟨(⟨c, le j c.2⟩ : K) • 1, mul_one _, fun i => by rw [map_smul]; exact mul_mem c.2 (h1 i)⟩ }
  obtain ⟨y, a, c⟩ := (Subfield.closure_le (t := (A.toIntermediateField fun x h =>
    A.inv_mem_of_algebraic (x := ⟨x, h⟩) (al j x)).toSubfield)).2 (by
      rintro x (h | h)
      exacts [A.algebraMap_mem ⟨x, h⟩, ⟨_, rfl, h3 ⟨x, h⟩⟩]) m
  obtain rfl : y = (⟨z, m'⟩ : K) • 1 := Subtype.ext (a.trans (mul_one z).symm)
  obtain ⟨i, w⟩ := Finsupp.ne_iff.1 (v.repr.map_ne_zero_iff.2 (one_ne_zero (α := L)))
  have := c i
  rw [map_smul] at this
  exact mul_div_cancel_right₀ z (fun y => w (Subtype.ext y) : (v.repr 1 i).1 ≠ 0) ▸ div_mem this (h1 i)
def finrankBound {G : Type} [Group G] (k : G →* valuationSubringArithmeticAction) (S : Subring ℂ) (h : ∀ g, ∀ x ∈ S, k g x ∈ S) : G →* S ≃+* S :=
  .mk' (fun g => ⟨⟨fun x => ⟨_, h g _ x.2⟩, fun x => ⟨_, h g⁻¹ _ x.2⟩, fun x => Subtype.ext (show k g⁻¹ (k g x) = x by
    rw [map_inv]; exact (k g).symm_apply_apply _), fun x => Subtype.ext (show k g (k g⁻¹ x) = x by
      rw [map_inv]; exact (k g).apply_symm_apply _)⟩,
    fun _ _ => Subtype.ext (map_mul _ _ _), fun _ _ => Subtype.ext (map_add _ _ _)⟩) fun g g' =>
    RingEquiv.ext fun x => Subtype.ext (congrArg (· x.1) (map_mul k g g'))
def mvPolynomialInProof_7 (p j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ))
theorem isPrimitiveRootMvPolynomial (j : ℕ) : IsPrimitiveRoot (mvPolynomialInProof_7 p j) (p ^ j) := Complex.isPrimitiveRoot_exp _ (pp j).ne'
theorem mvPolynomialEqOne_5 (j : ℕ) : mvPolynomialInProof_7 p (j + 1) ^ p = mvPolynomialInProof_7 p j := by
  have := evalIdentity_12 (p := p)
  rw [mvPolynomialInProof_7, mvPolynomialInProof_7, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp; ring
theorem aevalIdentity_3 (σ : valuationSubringArithmeticAction) : ApprSubringCondition σ (cyclotomicCharacter ℂ p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pp i).ne'⟩
  exact (cyclotomicCharacter.spec p σ ζ h).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem padicIntIffMvPolynomial {σ : valuationSubringArithmeticAction} {j : ℕ} : PadicInt.toZModPow j (cyclotomicCharacter ℂ p σ).1 = 1 ↔ σ (mvPolynomialInProof_7 p j) = mvPolynomialInProof_7 p j := by
  have o := aevalIdentity_3 (p := p) 1 j _ (isPrimitiveRootMvPolynomial j).pow_eq_one
  rw [map_one] at o
  rw [aevalIdentity_3 σ j _ (isPrimitiveRootMvPolynomial j).pow_eq_one, ← map_one (PadicInt.toZModPow (p := p) j)]
  exact ⟨fun h => (congrArg _ ((ZMod.val_cast_of_lt (PadicInt.appr_lt _ j)).symm.trans ((congrArg ZMod.val h).trans
    (ZMod.val_cast_of_lt (PadicInt.appr_lt _ j))))).trans o.symm, fun h => congrArg (Nat.cast : ℕ → ZMod (p ^ j))
      ((isPrimitiveRootMvPolynomial j).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (h.trans o))⟩
variable (u e t) in
def subgroupInProof_8 : Subgroup valuationSubringArithmeticAction where
  carrier := subgroupInProof_15 u e t
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {a _} h h' => ⟨fun f => (congrArg a (h'.1 f)).trans (h.1 f), fun f => (congrArg a (h'.2 f)).trans (h.2 f)⟩
  inv_mem' := fun {a} h => ⟨fun f => a.symm_apply_eq.2 (h.1 f).symm, fun f => a.symm_apply_eq.2 (h.2 f).symm⟩
variable (u e t) in
def ofRealIdentity : subgroupInProof_8 u e t →* ℤ_[p]ˣ := (cyclotomicCharacter ℂ p).comp (subgroupInProof_8 u e t).subtype
theorem valuationIff_21 {g : subgroupInProof_8 u e t} : g ∈ (ofRealIdentity u e t).ker ↔ ∀ j, g.1 (mvPolynomialInProof_7 p j) = mvPolynomialInProof_7 p j :=
  (Units.ext_iff.trans PadicInt.ext_of_toZModPow.symm).trans (forall_congr' fun j => by rw [← padicIntIffMvPolynomial, Units.val_one, map_one]; rfl)
abbrev subfieldInProof_13 (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ) (j : ℕ) : Subfield ℂ := Subfield.closure (e.range ∪ {t j, mvPolynomialInProof_7 p j} : Set ℂ)
theorem monotoneSubfield (h : SubmoduleMatrixCondition u e t) : Monotone (subfieldInProof_13 e t) := monotone_nat_of_le_succ fun j => Subfield.closure_le.2 (by
  rintro _ (v | rfl | rfl)
  exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _,
    mvPolynomialEqOne_5 (p := p) j ▸ pow_mem (Subfield.subset_closure (.inr (.inr rfl))) _])
theorem xIdentity_119 {j : ℕ} {b : Finset ℂ} {g : subgroupInProof_8 u e t} (h : g.1 (mvPolynomialInProof_7 p j) = mvPolynomialInProof_7 p j) (h' : ∀ a ∈ b, g.1 a = a) {x : ℂ}
    (m : x ∈ Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ)) : g.1 x = x :=
  (Subfield.closure_le (t := g.1.toRingHom.eqLocusField (RingHom.id ℂ))).2 (Set.union_subset (Subfield.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [g.2.1 f, g.2.2 j, h])) h') m
theorem xMemSubfield_2 (a : MetricBallCondition u e O) (h : SubmoduleMatrixCondition u e t) (b : Finset ℂ) {x : ℂ} (f : ∀ g ∈ (ofRealIdentity u e t).ker, (∀ a ∈ b, g.1 a = a) → g.1 x = x) :
    ∀ᶠ j in Filter.atTop, x ∈ Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ) := by
  have finsuppAntidiagIffDegree : Monotone fun j => Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ) := fun _ _ l =>
    Subfield.closure_mono (Set.union_subset_union_left _ (monotoneSubfield h l))
  obtain ⟨_, q⟩ := isLocalRingIdentity a _ finsuppAntidiagIffDegree fun f => Subfield.subset_closure (.inl (Subfield.subset_closure (.inl ⟨f, rfl⟩)))
  generalize (⨆ j, Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ)) = F at *
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    have k : ∀ j, ∀ z ∈ (e.range ∪ {t j, mvPolynomialInProof_7 p j} : Set ℂ), σ z = z := fun j z m =>
      σ.commutes ⟨z, (q _).2 ⟨j, Subfield.subset_closure (.inl (Subfield.subset_closure m))⟩⟩
    f ⟨σ.toRingEquiv, fun f => k 0 _ (.inl ⟨f, rfl⟩), fun j => k j _ (.inr (.inl rfl))⟩ (valuationIff_21.2 fun j => k j _ (.inr (.inr rfl)))
      fun z m => σ.commutes ⟨z, (q _).2 ⟨0, Subfield.subset_closure (.inr m)⟩⟩
  exact ((q _).1 y.2).elim fun i m => (Filter.eventually_ge_atTop i).mono fun j l => finsuppAntidiagIffDegree l m
theorem powBoundInProof_47 (a : MetricBallCondition u e O) {u₀ : mvPolynomialInProof_6 p} (s₀ : O →+* ℂ) (h : ∀ x : O, x.1 ∈ e.range → s₀ x ∈ u₀.W) (x : O) : u₀.v.ν (s₀ x) ≤ 1 := by
  have l : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  obtain ⟨f, m, z⟩ := (a.int _).1 x.2
  exact xMemSubring_2 (s₀.comp (Subring.inclusion l)) (fun r => ((u₀.hW _).1 (h _ r.2)).2) ⟨f, m, by
    rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ _ x f = 0 from Subtype.ext ((Polynomial.hom_eval₂ f _ O.subtype x).trans z),
      map_zero]⟩
theorem sLeCard (a : MetricBallCondition u e O) (g : MvPolynomialAevalCondition_7 u e u' s) {x : ℂ} (m : x ∈ O) : u'.v.ν (s x) ≤ 1 :=
  powBoundInProof_47 a (s.comp O.subtype) (fun _ ⟨f, y⟩ => (congrArg s y ▸ (g f).1 :)) ⟨x, m⟩

open Classical in
theorem linearIndependentMemSubmodule (finrankIdentity_2 : IsDomainIsDiscreteValuationRing_3) (fr : RangeGenCondition) (sp : PolynomialNatDegreeCondition) (h2 : 2 < p) (a : MetricBallCondition u e O) (h : SubmoduleMatrixCondition u e t) (g1 : MvPolynomialAevalCondition_7 u e u' s) (g2 : ∀ j, s (t j) ∈ u'.K)
    (N : Subgroup (subgroupInProof_8 u e t)) [N.Normal] [N.FiniteIndex] (b : Finset ℂ) (b1Impl : ∀ σ ∈ subgroupInProof_15 u e t, ∀ x ∈ b, σ x ∈ b)
    (b0Impl : ∀ x ∈ b, x ∈ O) (b2Impl : ∀ g ∈ N, ∀ x ∈ b, g.1 x = x) (b3Impl : ∀ g ∈ (ofRealIdentity u e t).ker, g ∉ N → ∃ (m k : ℕ) (x y : Fin k → ℂ),
      (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m) :
    ∃ (j n : ℕ) (x y : Fin (n + 1) → ℂ), (∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ submoduleInProof_28 p O ∧ w ∈ Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ) ∧
      ∀ g ∈ (ofRealIdentity u e t).ker, u'.v.ν (s (g.1 w)) ≤ p) ∧ (∀ g ∈ (ofRealIdentity u e t).ker, ∑ i, x i * g.1 (y i) = if g ∈ N then 1 else 0) ∧
      ∑ᶠ c : (ofRealIdentity u e t).ker ⧸ N.subgroupOf (ofRealIdentity u e t).ker, c.out.1.1 (y 0) = 1 := by
  have q1Impl : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize hH : (ofRealIdentity u e t).ker = H at b3Impl ⊢
  have kf : ∀ g : H, ∀ j, g.1.1 (mvPolynomialInProof_7 p j) = mvPolynomialInProof_7 p j := fun g => valuationIff_21.1 (hH ▸ g.2)
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  have on : ∀ c : H ⧸ N.subgroupOf H, c ≠ 1 → c.out.1 ∉ N := fun c z m => z (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ #({1}ᶜ : Finset (H ⧸ N.subgroupOf H)) := by
    obtain ⟨r, l, m⟩ := ((((continuous_pow #({1}ᶜ : Finset (H ⧸ N.subgroupOf H))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
      (inv_lt_one_of_one_lt₀ q1Impl)).and (lt_mem_nhds one_pos)).exists_lt
    exact ⟨r, m.2, l, m.1⟩
  choose! z z0 z1Impl z2Impl using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => sp p u e t O h2 a h u' s b r g1 g2 r1 b1Impl _ c.out.1.2
    (MonoidHom.mem_ker.1 (hH ▸ c.out.2 : c.out.1 ∈ (ofRealIdentity u e t).ker) ▸ aevalIdentity_3 (p := p) c.out.1.1) (by
      obtain ⟨m, k, x, y, v, q⟩ := b3Impl _ c.out.2 (on c w)
      by_contra! f
      exact pow_ne_zero m evalIdentity_12 (q.symm.trans (sum_eq_zero fun i _ => by rw [f _ (v i).2, sub_self, mul_zero])))
  obtain ⟨_, -⟩ := isLocalRingIdentity a _ (monotoneSubfield h) fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  obtain ⟨j, j1Impl, j2Impl⟩ := ((valuationLtOne_5 _ (monotoneSubfield h) (fun j x => J.isAlgebraicAdjoin_6 (RingHom.id ℂ) (fun _ m => Subfield.subset_closure (.inl m)) (a.alg x))
    b).and (Filter.eventually_all.2 fun c : {c : H ⧸ N.subgroupOf H // c ≠ 1} => xMemSubfield_2 a h b (x := z c) fun g v w =>
      z1Impl c c.2 _ g.2 (MonoidHom.mem_ker.1 v ▸ aevalIdentity_3 (p := p) g.1) w)).exists
  obtain ⟨O', _, _, _, e', i', r'⟩ := finrankIdentity_2 p u e t O h2 a h j _ (isPrimitiveRootMvPolynomial j).pow_eq_one
  have le : e.range ≤ e'.range := fun x v => r'.ge (Subring.subset_closure (.inl v))
  obtain ⟨n, x, x0, li, isUnitEqMul⟩ := (fr O' e' b i' fun x v => (isIntegralInProof_64 le ((a.int _).1 (b0Impl x v))).isAlgebraic).2
  have toPArithmeticAction : e'.range ≤ O := r'.trans_le (subringLeO a h j (isPrimitiveRootMvPolynomial j).pow_eq_one)
  have ratFuncEqTop : ∀ y ∈ e'.range, y ∈ Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ) ∧ ∀ g : H, g.1.1 y = y := fun y v =>
    have w := Subfield.subring_closure_le _ (r'.le v)
    ⟨Subfield.subset_closure (.inl w), fun g => xIdentity_119 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w))⟩
  let S := O ⊓ (Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ)).toSubring
  replace isUnitEqMul : ∀ y, y ∈ Submodule.span e'.range (Set.range x) ↔ y ∈ S := fun y => (isUnitEqMul y).trans
    ⟨fun v => ⟨xMemO_8 a (isIntegralInProof_64 toPArithmeticAction v.2), Subfield.closure_le.2 (Set.union_subset (fun y v => (ratFuncEqTop y v).1) fun _ v =>
      Subfield.subset_closure (.inr v)) v.1⟩, fun v => ⟨Subfield.closure_le.2 (Set.union_subset (Subfield.closure_le.2 fun y v =>
        Subfield.subset_closure (.inl (r'.ge (Subring.subset_closure v)))) fun _ v => Subfield.subset_closure (.inr v)) v.2,
      isIntegralInProof_64 le ((a.int _).1 v.1)⟩⟩
  let α : H ⧸ N.subgroupOf H →* S ≃+* S := QuotientGroup.lift _ (finrankBound ((subgroupInProof_8 u e t).subtype.comp H.subtype) S fun g y v =>
    ⟨oMembership_8 a g.1.2.1 v.1, (Subfield.closure_le (t := Subfield.comap g.1.1.toRingHom
      (Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ)))).2 (Set.union_subset (fun y w =>
      (congrArg (· ∈ Subfield.closure (subfieldInProof_13 e t j ∪ b : Set ℂ)) (xIdentity_119 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w)))).mpr (Subfield.subset_closure (.inl w)))
      fun y w => Subfield.subset_closure (.inr (b1Impl _ g.1.2 y w))) v.2⟩) fun g v =>
    RingEquiv.ext fun y => Subtype.ext (xIdentity_119 (kf g j) (b2Impl _ v) y.2.2)
  have hOneBound_38 : ∀ (g : H) y, (α g y).1 = g.1.1 y := fun _ _ => rfl
  have hOutIdentity_2 : ∀ c y, (α c y).1 = c.out.1.1 y := fun c y => by rw [← hOneBound_38, QuotientGroup.out_eq']
  have bs : ∀ y ∈ b, y ∈ S := fun y v => ⟨b0Impl y v, Subfield.subset_closure (.inr v)⟩
  choose! m k matrixLog matrixInProof_43 v1 v2 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => b3Impl _ c.out.2 (on c w)
  have : ∀ c, c ≠ 1 → ∃ d ∈ Ideal.span (Set.range fun y => α c y - y), r < u'.v.ν (s d.1) := fun c w =>
    ⟨_, Ideal.subset_span ⟨⟨z c, z0 c w, j2Impl ⟨c, w⟩⟩, rfl⟩, (z2Impl c w).trans_eq (congrArg (fun y => u'.v.ν (s (y - _))) (hOutIdentity_2 c ⟨z c, z0 c w, j2Impl ⟨c, w⟩⟩).symm)⟩
  choose! d d1 d2 using this
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ := evalIdentity_3 α (fun i => ⟨x i, (isUnitEqMul _).1 (Submodule.subset_span ⟨i, rfl⟩)⟩) (Subtype.ext x0) (fun c f q i =>
    Subtype.ext (congrArg (fun z : e'.range => z.1) (Fintype.linearIndependent_iff.1 li (fun i => ⟨c i, r'.ge (subEqSubmoduleSystem finrankIdentity_2 fr h2 a h j
      (isPrimitiveRootMvPolynomial j).pow_eq_one (c i).2.1 (j1Impl _ (c i).2.2 ((xMemSubfield_2 a h ∅ fun g v _ => congrArg Subtype.val
        (f i (⟨g, hH ▸ v⟩ : H))).exists.elim fun l w => le_iSup (subfieldInProof_13 e t) l (by simpa using w))))⟩)
      ((sum_congr rfl fun i _ => mul_comm _ _).trans ((map_sum S.subtype _ _).symm.trans (congrArg Subtype.val q))) i))) (fun y => by
    obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((isUnitEqMul y).2 y.2)
    exact ⟨fun i => ⟨c i, toPArithmeticAction (c i).2, (ratFuncEqTop _ (c i).2).1⟩, fun i g => Subtype.ext ((hOutIdentity_2 g _).trans ((ratFuncEqTop _ (c i).2).2 _)),
      Subtype.ext ((map_sum S.subtype _ _).trans ((sum_congr rfl fun i _ => mul_comm _ _).trans q)).symm⟩) (fun c => p ^ m c) d (fun c w => ⟨by
    rw [show (p : S) ^ m c = ∑ i, ⟨_, bs _ (v1 c w i).1⟩ * (α c ⟨_, bs _ (v1 c w i).2⟩ - ⟨_, bs _ (v1 c w i).2⟩) from
      Subtype.ext (by simp [hOutIdentity_2, v2 c w])]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), d1 c w⟩) fun c g => by simp
  rw [prod_pow_eq_pow_sum] at y1Impl y2 hRLeY
  generalize ∑ c ∈ {1}ᶜ, m c = M at y1Impl y2 hRLeY
  have pm := pow_ne_zero M (evalIdentity_12 (p := p))
  refine ⟨j, n, x, fun i => (Y i).1 / p ^ M, ?_, fun g v => ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · have := (isUnitEqMul _).1 (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨oLeSubmodule this.1, this.2, fun g _ => (sLeCard a g1 (oMembership_8 a g.2.1 this.1)).trans q1Impl.le⟩
    refine ⟨⟨M, (mul_div_cancel₀ _ pm).symm ▸ (Y i).2.1⟩, div_mem (Y i).2.2 (pow_mem (natCast_mem _ p) M), fun g v => ?_⟩
    obtain ⟨Z, q⟩ := hRLeY (⟨g, v⟩ : H) i
    have l := sLeCard a g1 Z.2.1
    rw [show Z.1 = (∏ c ∈ {1}ᶜ, (d c).1) * g.1 ((Y i).1 / p ^ M) by
      rw [map_div₀, map_pow, map_natCast, ← mul_div_assoc, eq_div_iff pm, mul_comm]
      simpa [hOneBound_38] using congrArg Subtype.val q.symm, map_mul, map_mul, map_prod, map_prod] at l
    rw [← inv_mul_le_one₀ (one_pos.trans q1Impl)]
    refine (mul_le_mul_of_nonneg_right (r2.trans ?_) (u'.v.ν.nonneg _)).trans l
    rw [← prod_const]
    gcongr with c w
    exact (d2 c (by simpa using w)).le
  · have := congrArg Subtype.val (y1Impl (⟨g, v⟩ : H))
    simp only [map_div₀, map_pow, map_natCast, ← mul_div_assoc, ← sum_div, div_eq_iff pm]
    simpa [hOneBound_38, apply_ite Subtype.val, Subgroup.mem_subgroupOf] using this
  · simp only [finsum_eq_sum_of_fintype, map_div₀, map_pow, map_natCast, ← sum_div, div_eq_iff pm]
    simpa [hOutIdentity_2] using congrArg Subtype.val y2

end PureShimura.SenOperators.PrimeValuationSubringCondition_3
