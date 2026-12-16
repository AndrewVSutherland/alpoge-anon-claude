import P.DiophantineApplications.TwoAdicResidueFields.Term2

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : ValuationEvalCondition D B T}
local notation "ι" => algebraMap K F
def polynomialMvPolynomial (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def etaleLam (δ : F → F) (r : K) (i : Fin 4) : F := polynomialMvPolynomial (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def tendstoGtAtTop_2 (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ tendstoGtCoeff (a⁻¹ • D) (algebraMapMemV m u) (algebraMapMemV m fun i => ι (polynomialMvPolynomial 1 (b / a) i)) (algebraMapMemV m (etaleLam δ (b / a))) δ}
    {x | x ∈ tendstoGtCoeff (a⁻¹ • D) (algebraMapMemV m u) (algebraMapMemV m fun i => ι (polynomialMvPolynomial 1 (b / a) i)) (algebraMapMemV m (etaleLam δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {psImpl D u (fun i => ι (polynomialMvPolynomial a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (polynomialMvPolynomial a b q.1 - polynomialMvPolynomial a b q.2)}
theorem finiteIUnionFiniteToSet (a b : K) (δ : F → F) : (tendstoGtAtTop_2 D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem subringIdentityIdentity_64 (c : K) (g : F) : subringIdentity (c • D) g = ι c * subringIdentity D g := by
  rw [subringIdentity, subringIdentity, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem mulEqMvPolynomial (c : K) (δ q : F → F) (g h : F) : natDegreeIdentity (c • D) δ q g h = ι c ^ 2 * natDegreeIdentity D δ q g h := by
  simp only [natDegreeIdentity, subringIdentityIdentity_64, jjImpl, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem mapSubMapZeroEq (a b : K) : ∀ i, polynomialMvPolynomial (ι a) (ι b) i = ι (polynomialMvPolynomial a b i) :=
  castAddEqV (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem subringIdentityIdentity_171 (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : subringIdentityColIdentity D u i j = subringIdentity D (u i / u j) := (subringIdentityIdentity_6 (hu i) (hu j)).symm
theorem edgeLePrimrecSucc_2 (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (rtImpl : ∀ e i j, u i / u j ∈ matrixInProof_24 C e) (e : KillKillData C) {i j : Fin 4} (c : K)
    (hT : subringIdentity D (u i / u j) - ι c ∈ matrixInProof_24 C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (subringIdentity D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b1Impl, -, b3Impl, -, pointSubmoduleLePow⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [subringIdentityIdentity_6 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := oneIdentity_34 b1Impl (div_ne_zero (N i) (N j)) (by
      rw [← (pointSubmoduleLePow _ (rtImpl e i j)).1, map_div₀, a, div_self (valuationPos _ (N j)).ne', normRightCongrRight])
    have := valuationSubringMembership_4 b1Impl b3Impl 1 _ k.le
    rw [one_smul] at this
    rw [(pointSubmoduleLePow _ hT).1, subringIdentity, div_eq_mul_inv (D _)]
    exact (primrecSuccIff_2 b1Impl).1 (sub_mem (mul_mem this (subsemiringDepEqMul k)) (algebraMapMemValuationSubring b1Impl c))

theorem logHeightLeMul [IsAlgClosed K] [CharZero K] (s : LevelSeven.SubMatrixRelEqCases D u) (f : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ subalgebraInProof_6 (a⁻¹ • D) (algebraMapMemV m u) ∈ B) (hT : ∀ δ q, tendstoGtAtTop_2 D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : KillKillData C, MatrixAlgCondition u (C.S e.1))
    (notBallCountable : ∀ e m, subringInProof_5 u m (W C e) → SubringLamCondition u m (W C e)) {L : Γ} (hLNonneg : L ≠ 0) (hPrimrecSuccEqZero_10 : primrecSucc L = 0)
    (hL : ∀ x, subfieldInProof_2 u (C.S x).finsuppStrictBound → (∀ i j, i ≠ j → (C.S x).finsuppStrictBound (subringIdentity D (u i / u j)) = L) ∧
      (C.S x).finsuppStrictBound (gam D u) ≤ (C.S x).finsuppStrictBound 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).finsuppStrictBound (natDegreeIdentity D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : KillKillData C} {v : Valuation F Γ} (hvImpl : PlacePrimrecSuccCondition_2 (C.S e0.1) (C.q e0.1 e0.2) (matrixInProof_24 C e0) e0.2 v) (v0 : v (u 0) < maxCoordinateValuation v u)
    (va : v (u 1) = v (u 3) → v (subringIdentity D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (subringIdentity D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, SubalgebraAddBoundMatrixIdentityData E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = subringIdentity D (u i / u j) - ι (polynomialMvPolynomial a b i - polynomialMvPolynomial a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = psImpl D u (fun i => ι (polynomialMvPolynomial a b i)) i j := fun i j => by rw [hp, psImpl, subringIdentityIdentity_171 s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ matrixInProof_24 C e ∧ u i / u j ∈ matrixInProof_24 C e ∧ ι 2 ∈ matrixInProof_24 C e ∧ ι (polynomialMvPolynomial a b i - polynomialMvPolynomial a b j) ∈ matrixInProof_24 C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : SubfieldExplicitInequalities u C := ⟨s.ne, fun e i j => (tm e i j).2.1, notBallCountable, mv⟩
  have two : ∀ x, (C.S x).finsuppStrictBound 2 = (C.S C.root).finsuppStrictBound 2 := fun x => by
    simpa only [map_ofNat] using algebraMapIdentity_26 C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (valuationPos (C.S C.root).finsuppStrictBound (two_ne_zero (α := F))).ne'
  have elimIdentity_3 := fun j => mapDivDivLeOneEq (j := j) s.ne fun i j => (hvImpl.2.2.2.2 _ (N.rtImpl e0 i j)).2
  have s0 : subringInProof_5 u 0 (W C e0) := (unfoldLeSupLe _ _ _).lt_of_ne fun z => v0.ne (elimIdentity_3 0 z)
  have starIdentitySubEqAddNeg : SubringLamCondition u 0 v := fun i hi => elimIdentity_3 i (notBallCountable e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', psImpl, subringIdentityColIdentity]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = gam D u) →
      ∀ x m, SubringLamCondition u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (p (I m) (J m)) ≤ (C.S C.root).finsuppStrictBound 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, SubringLamCondition u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact edgeLePrimrecSucc_2 s.ne (fun i => (hB i).1) N.rtImpl e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.iteratedPreimage (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 hLNonneg)
      (by rw [primrecSuccIdentity t0 hLNonneg, hPrimrecSuccEqZero_10, (C.S _).hPrimrecSuccEqZero, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (notBallCountable e m c)) fun e c => r e 0 (c.subalgebraSubring 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact statement_eq_proof_type (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (oneIdentity_34 hvImpl.1 (k e0 0 s0).1 ((hvImpl.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show polynomialMvPolynomial a b 1 - polynomialMvPolynomial a b 3 = a from sub_zero a]; exact va ((starIdentitySubEqAddNeg 1 (by decide)).trans (starIdentitySubEqAddNeg 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show polynomialMvPolynomial a b 2 - polynomialMvPolynomial a b 3 = b from sub_zero b]; exact vb ((starIdentitySubEqAddNeg 2 (by decide)).trans (starIdentitySubEqAddNeg 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = gam D u := by
    simp only [hp', psImpl, gam, ← subringIdentityIdentity_171 s.ne, subringIdentityColIdentity, map_sub, map_zero, polynomialMvPolynomial,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hSubEqGam : p 2 1 - p 3 0 = gam D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have q1Impl := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (castAddEqV (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have q2Impl := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (castAddEqV (Or.inl rfl) (Or.inr hSubEqGam) (Or.inr hSubEqGam) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u → (C.S x).finsuppStrictBound (u j) = maxCoordinateValuation (C.S x).finsuppStrictBound u →
      (C.S x).finsuppStrictBound (p i j) ≤ (C.S C.root).finsuppStrictBound 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, prodEqMul⟩ : ∃ m, SubringLamCondition u m (C.S x).finsuppStrictBound ∧ i ≠ m ∧ j ≠ m := by
      rcases subfieldSubring (C.S x).finsuppStrictBound u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.subalgebraSubring m, z⟩
      · exact ⟨m, (notBallCountable ⟨x, (N.differentiableOnGtFderiv x).some⟩ m (c.totalDegreeIffEval _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have tendstoGtAtTop : ∀ i, (C.S x).finsuppStrictBound (p i i) ≤ (C.S C.root).finsuppStrictBound 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).finsuppStrictBound (p i j) ≤ (C.S C.root).finsuppStrictBound 2 * L → (C.S x).finsuppStrictBound (p i k) ≤ (C.S C.root).finsuppStrictBound 2 * L →
        (C.S x).finsuppStrictBound (p j k) ≤ (C.S C.root).finsuppStrictBound 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).finsuppStrictBound.map_sub_le c' c
    have key : ∀ m, SubringLamCondition u m (C.S x).finsuppStrictBound → ∀ i, i ≠ m → (C.S x).finsuppStrictBound (p (algebraMapMemV m id 2) i) ≤ (C.S C.root).finsuppStrictBound 2 * L :=
      castAddEqV (fun o => castAddEqV (fun z => (z rfl).elim) (fun _ => q2Impl x 0 o) (fun _ => tendstoGtAtTop 2) fun _ => q1Impl x 0 o)
        (fun o => castAddEqV (fun _ => q2Impl x 1 o) (fun z => (z rfl).elim) (fun _ => tr (q1Impl x 1 o) (tendstoGtAtTop 2)) fun _ => tendstoGtAtTop 3)
        (fun o => castAddEqV (fun _ => tendstoGtAtTop 0) (fun _ => tr (q1Impl x 2 o) (tendstoGtAtTop 1)) (fun z => (z rfl).elim)
          fun _ => tr (q2Impl x 2 o) (tendstoGtAtTop 3))
        fun o => castAddEqV (fun _ => q1Impl x 3 o) (fun _ => tendstoGtAtTop 1) (fun _ => tr (q2Impl x 3 o) (tendstoGtAtTop 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j prodEqMul)
  have sz : ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound (ι (polynomialMvPolynomial a b i - polynomialMvPolynomial a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.detNeAlgebraMap m)).1 i j c
    have k' := (pp _ i j (N.detNeAlgebraMap m i) (N.detNeAlgebraMap m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 hLNonneg) TwoAdicEighthPowers.normBoundInProof_5)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [algebraMapIdentity_26 C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).finsuppStrictBound.map_eq_of_sub_lt k', k]
  have mulBoundInProof : ∀ x, (C.S x).finsuppStrictBound (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show polynomialMvPolynomial a b 1 - polynomialMvPolynomial a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero hLNonneg (by rw [← mulBoundInProof C.root, z]; simp)
  have ta : ∀ i, ι (polynomialMvPolynomial 1 (b / a) i) = ι a⁻¹ * ι (polynomialMvPolynomial a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (castAddEqV (P := fun i => polynomialMvPolynomial 1 (b / a) i = a⁻¹ * polynomialMvPolynomial a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound (ι (polynomialMvPolynomial 1 (b / a) i) - ι (polynomialMvPolynomial 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, mulBoundInProof, sz x i j c, inv_mul_cancel₀ hLNonneg]
  have sum : ∀ x y : K, ι (polynomialMvPolynomial x y 0) + ι (polynomialMvPolynomial x y 2) = ι (polynomialMvPolynomial x y 1) + ι (polynomialMvPolynomial x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (polynomialMvPolynomial 1 (b / a) i), fun i => ι (polynomialMvPolynomial (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 c3Impl => ?_⟩
  · rw [show (fun i => ι (polynomialMvPolynomial (l 1) (l (b / a)) i)) = etaleLam (matrixIdentity_10 C e) (b / a) from funext fun i => by
      rw [etaleLam, matrixIdentity_10, hl, hl, mapSubMapZeroEq]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show psImpl (a⁻¹ • D) u (fun i => ι (polynomialMvPolynomial 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', psImpl, subringIdentityColIdentity, subringIdentityIdentity_64, ta]; ring, map_mul, mulBoundInProof, mul_inv_le_iff₀ (zero_lt_iff.2 hLNonneg), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (polynomialMvPolynomial 1 (b / a) i - polynomialMvPolynomial 1 (b / a) j)
    have e1 : ι r * ι r = ι (polynomialMvPolynomial 1 (b / a) i) - ι (polynomialMvPolynomial 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (polynomialMvPolynomial (l 1) (l (b / a)) i - polynomialMvPolynomial (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := maxChoiceMapMul (C.S x) d
    have o : ∀ i, (C.S x).finsuppStrictBound (ι (polynomialMvPolynomial 1 (b / a) i)) ≤ (C.S x).finsuppStrictBound 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [polynomialMvPolynomial]
      · have := un x i 3 c
        rw [show polynomialMvPolynomial 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).finsuppStrictBound.valuationSubring,
        (C.S x).δ d (ι (polynomialMvPolynomial 1 (b / a) i)) = ι (polynomialMvPolynomial (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine castAddEqV ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [polynomialMvPolynomial, totalDegreeEqElim ap]⟩
      have := totalDegreeLeMax ap (o 1) (o 2)
      rwa [hl x d (polynomialMvPolynomial 1 (b / a) 1), hl x d (polynomialMvPolynomial 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨y1Impl, _, k1Impl⟩ := k i
    obtain ⟨y2, _, k2Impl⟩ := k j
    obtain ⟨hRLeY, _, k3⟩ := totalDegreeLeMax ap (o i) (o j)
    obtain ⟨maxInProof, _, k4⟩ := totalDegreeEqAeval_4 ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).finsuppStrictBound.valuationSubring :=
      (congrArg (C.S x).finsuppStrictBound e1).trans_le (((C.S x).finsuppStrictBound.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at k3
    rw [hl x d r] at k4
    rw [show ι (r * l r - (polynomialMvPolynomial (l 1) (l (b / a)) i - polynomialMvPolynomial (l 1) (l (b / a)) j) / 2) = y1Impl - y2 + hRLeY - ι r * ι r * maxInProof by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (k3 - k4 + k1Impl - k2Impl) / 2]
    vr
  · rw [mulEqMvPolynomial, map_mul, map_pow, mulBoundInProof, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 hLNonneg) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 c3Impl

end Arithmetic.FourTermFunctionFields
