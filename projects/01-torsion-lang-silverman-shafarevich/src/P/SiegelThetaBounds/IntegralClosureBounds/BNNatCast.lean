import P.SiegelThetaBounds.IntegralClosureBounds.NatDegreeSubmodule

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem powBoundInProof (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem Bd.add {x y : ℝ} {a : ℕ} (h : Bd x a) (h' : Bd y a) : Bd (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem Bd.mono {x : ℝ} {a b : ℕ} (h : Bd x a) (l : a ≤ b) : Bd x b := ⟨h.1, h.le l⟩
theorem Bd.subringLinearMap {m Y : ℕ} (h : m ≤ 2 ^ Y) : Bd m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem aMembership_5 {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ subringInProof_12 T) : a ∈ subringInProof_12 T := by
  have := mul_mem (subringMembership_4 T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem aMembership_16 {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ subringInProof_12 T) : a ∈ subringInProof_12 T :=
  aMembership_5 (N := N) (by omega) (by simpa using h)

theorem valuationLeMul_2 {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [algebraMapInProof_2 φ (natCast_mem _ N) ha, padicValNatIdentity, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem evalIff {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, HsImpl T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : submoduleCompletion (subringInProof_12 T) b a D B) : HsImpl T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ subringInProof_15 T := aMemO.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (oneBound_41 _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (aMemO.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (valuationLeMul_2 φ hN (aMembership_16 hN (hb i).aMembership)).trans ((hb i).2 φ ρ r1 r2)
  rw [algebraMapInProof_2 φ (natCast_mem _ _) (aMembership_16 (pow_pos hN D) (aMembership_6 ha)), padicValNatIdentity, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem natAbsInProof_17 {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, HsImpl T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : HsImpl T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ subringInProof_15 T := aMemO.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases valueEqZero_27 : V = 0
    · simp [valueEqZero_27]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m valueEqZero_27)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (aMemO.1 (hc k).1 O hO) (pow_mem l _))
  have hV := aMembership_5 hν (aMembership_6 h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [valueEqZero_2, addNePadicValRat φ (sum_mem fun k _ => mul_mem (hc k).aMembership (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    algebraMapEqSum φ _ fun k _ => mul_mem (hc k).aMembership (pow_mem hV k), algebraMapInProof_2 φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [algebraMapInProof_2 φ (hc _).aMembership (pow_mem hV _), valuationEqUnder φ hV, padicValIntIdentity] at this
  have hb := normLeRange_2 (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [algebraMapInProof_2 φ (natCast_mem _ _) hV, padicValNatIdentity, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem mvPolynomialIdentity_80 {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (mvPolynomialInProof_8 b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (mvPolynomialInProof_8 b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem polynomialIdentity_2 (p1 : colIdentityMemValuationSubring) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, HsImpl T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, submoduleInProof_10 (Q.coeff k) X (2 ^ X)) (hz : HsImpl T z X (2 ^ X)) (e : Q.eval₂ (mvPolynomialInProof_8 b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, HsImpl T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have matrixLog : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := Bd.subringLinearMap hN'
  have indepCondition : Bd ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, HsImpl T ((N ^ X : ℕ) * mvPolynomialInProof_8 b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (evalIff hN (powBoundInProof X) hb (fun O γ g1 g2 => valuationLePow_8 g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [aevalIdentity_32, mvPolynomialIdentity_3 φ fun i => aMembership_16 hN (hb i).aMembership]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((Bd.evalEqSuccAbove X).mul ((Bd.evalEqSuccAbove X).pow le_rfl))).le (by omega))
  have s2 : HsImpl T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((HsImpl.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (Bd.evalEqSuccAbove X)).le (by omega))
  have s3Impl := natAbsInProof_17 (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * mvPolynomialInProof_8 b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (powBoundInProof (3 * (X * X) + 1))
    (fun k => ((s1 k).intermediateFieldGt (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, HsImpl.aevalIff (by positivity)])).mono le_rfl
      ((Bd.evalEqSuccAbove _).add (Bd.evalEqSuccAbove _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have normIff : Bd n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact indepCondition.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (normIff.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((HsImpl.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((HsImpl.natCast N).mul (HsImpl.natCast (c i))).mul s3Impl)).mono (D' := 8 * (X * X)) (by omega)
    ((((normIff.mul (Bd.evalEqSuccAbove X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (Bd.contDiffAtEqFderiv_2 (hc i))).mul
      (normIff.mul ((Bd.contDiffAtEqFderiv_2 dX).mul (Bd.evalEqSuccAbove _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem submoduleIdentity_23 {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ submoduleMatrix_5 ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (submoduleMatrix_5 ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem finrankBound_2 {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ submoduleMatrix_5 ξ) {V : L} (hV : V ∈ submoduleMatrix_5 ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (submoduleMatrix_5 ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem bMemSubmoduleMatrix {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : submoduleMatrix_5 T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem isAlgebraicAdjoin_2 {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((isIntegralIffPolynomial (algebraMap B L)).2 fun O hO =>
    (isIntegralIffPolynomial (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (isIntegralIffPolynomial (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem isTranscendenceBasisInProof [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ subringInProof_12 T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (submoduleMatrix_5 T') L := isAlgebraicAdjoin_2 (A := submoduleMatrix_5 T) (bMemSubmoduleMatrix fun i => mem_algebraicClosure_iff'.2
    ((isIntegralIffPolynomial (algebraMap (submoduleMatrix_5 T') L)).2 fun O hO => aMemO_2.1 (h i) O (fun i => hO ⟨_, intermediateFieldSubsetAdjoinMem T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem specMatrixLog_2 (p1 : colIdentityMemValuationSubring) (sh : MvPolynomialTotalDegreeCondition_17) (h3 : H3Impl) (h6Impl : CharZeroIsAlgClosedCondition_6) (semiconjByMatrix : CharZeroIsAlgClosedCondition_55) : CharZeroIsAlgClosedCondition_20 := by
  intro m C
  let specInProof : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let specInProof_3 : ℕ → ℕ := fun X => 8 * (specInProof X * specInProof X)
  obtain ⟨c, hc⟩ : PbImpl fun X => 4 * (specInProof_3 X * X) + 4 * (X * specInProof X) + 4 * specInProof X := by
    have matrixLog := PbImpl.idImpl.mul PbImpl.idImpl
    have bAImpl : PbImpl specInProof := (((((matrixLog.add (PbImpl.const 2)).mul matrixLog).add ((PbImpl.idImpl.add (PbImpl.const 1)).mul PbImpl.idImpl)).add matrixLog).add
      PbImpl.idImpl).add (PbImpl.const 3)
    exact (((PbImpl.const 4).mul (((PbImpl.const 8).mul (bAImpl.mul bAImpl)).mul PbImpl.idImpl)).add ((PbImpl.const 4).mul (PbImpl.idImpl.mul bAImpl))).add
      ((PbImpl.const 4).mul bAImpl)
  obtain ⟨C', semiconjByMatrix⟩ := semiconjByMatrix m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, zMod_10, argInProof_3, hMulEqZero_9, M⟩ := semiconjByMatrix F S P hP
  have hc : 4 * (specInProof_3 X * X) + 4 * (X * specInProof X) + 4 * specInProof X ≤ X ^ c := hc X (by omega)
  have charpolyCarrier_2 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left hMulEqZero_9 c
  have hA : specInProof X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : specInProof_3 X = 8 * (specInProof X * specInProof X) := rfl
  generalize specInProof X = A at *
  have := M.basis.isAlgebraic_field
  choose subgroupInProof_8 monoMvPolynomial hDLeG using M.poly
  have subsetAdjoinMemRangeSelf_2 : ∀ i, ξ i ∈ subringInProof_12 T := fun i => aMembership_16 M.pos (M.hs i).aMembership
  have : FiniteDimensional (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : asIdealEqP T (N * ξ i₀) ≤ X := (minpolyLeFinrank (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (submoduleMatrix_5 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, valuationLtOne_3, psImpl⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have psImpl : ∀ k, submoduleInProof_10 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (psImpl X _ (powBoundInProof X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Bd.starIdentity X).pow dg).2
  have EvalEvalCondition : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) valuationLtOne_3
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.optionEquivLeftEqAeval, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), valueEqZero_2])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval subgroupInProof_8 f) = mvPolynomialInProof_8 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [hDLeG]; rfl
  have bN := Bd.subringLinearMap M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, eQImpl⟩ : ∃ Q, submoduleInProof_10 Q (X ^ c) (2 ^ X ^ c) ∧ mvPolynomialInProof_8 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have spanToList : ∀ n : ℤ, n.natAbs = N → submoduleInProof_10 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (submoduleInProof_10.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval subgroupInProof_8 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((spanToList _ (by simp)).mul (submoduleInProof_10.mprInProof _ fun k hk =>
        ((psImpl (k + 1)).comp (powBoundInProof X) monoMvPolynomial).mul ((((spanToList _ (by simp)).mul (submoduleInProof_10.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Bd.evalEqSuccAbove X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Bd.evalEqSuccAbove X).mul ((Bd.contDiffAtEqFderiv_2 (Finset.card_range X).le).mul (((Bd.evalEqSuccAbove _).mul ((Bd.evalEqSuccAbove X).pow le_rfl)).mul
        (Bd.evalEqSuccAbove _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (mvPolynomialInProof_8 T) (N * ξ i₀) = 0 := by rw [← eval_map, valuationLtOne_3, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have matrixMvPolynomial_5 := psImpl 0
  generalize p.coeff 0 = G at EvalEvalCondition eQImpl matrixMvPolynomial_5
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => EvalEvalCondition (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ matrixMvPolynomial_5 : submoduleInProof_10 (MvPolynomial.C g) _ _).mono le_rfl ((Bd.evalEqSuccAbove _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) eQImpl
      rw [hg, algebraMapInProof_2 ev (subsetAdjoinMemRangeSelf_2 _) (aevalMemAdjoin _ subsetAdjoinMemRangeSelf_2 Q), mvPolynomialIdentity_3 ev subsetAdjoinMemRangeSelf_2] at this
      simpa [M.optionEquivLeftEqAeval] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, hValuePos_28, he, q1Impl, q2Impl, q3Impl⟩ := sh _ G EvalEvalCondition
  have instLogDetMax := (p1 _ _ _ _ matrixMvPolynomial_5).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have onePointValuationBound : ∀ j, submoduleInProof_10 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), submoduleInProof_10 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((submoduleInProof_10.C _).mul (submoduleInProof_10.X k)).mono (by omega) (by simpa using (Bd.contDiffAtEqFderiv_2 ((he i).2.trans (Nat.succ_le_succ instLogDetMax))).2)
    exact Fin.cases (matrixMvPolynomial_5.mono (by omega) ((Bd.evalEqSuccAbove _).le (by omega))) fun j =>
      ((this _ _).intermediateFieldGt (this _ _)).mono le_rfl (((Bd.evalEqSuccAbove _).add (Bd.evalEqSuccAbove _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => mvPolynomialInProof_8 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eVImpl := mvPolynomialIdentity_80 e G b (T 0 / e 0)
  simp only [← eT] at eVImpl
  change _ = T' 0 at eVImpl
  obtain ⟨N', n0, n1, n2Impl⟩ := polynomialIdentity_2 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using HsImpl.aevalIff (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (HsImpl.existsArithmeticAbelianHeights (T := T') j.succ).mono (by omega) (powBoundInProof A))
    (fun i => (he i).2.trans (by omega)) hValuePos_28 (Nat.pos_of_ne_zero d0) (by omega) q1Impl q2Impl (fun k => (q3Impl _ _ matrixMvPolynomial_5 k).mono
      (by omega) (by
        have := (((Bd.contDiffAtEqFderiv_2 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Bd.evalEqSuccAbove ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((HsImpl.existsArithmeticAbelianHeights 0).mono (by omega) (powBoundInProof A)) eVImpl
  simp only [← eT, ← hB] at n1 n2Impl
  have subalgebraExpSym : ∀ i, T i ∈ subringInProof_12 T' := fun i => aMembership_16 n0 (n2Impl i).aMembership
  have eA : subringInProof_12 T' = subringInProof_12 T := le_antisymm
    (fun a ha => aMemO_2.2 fun O h1 h2 => aMemO_2.1 ha O (fun j => aevalMemAdjoin O h1 _) h2)
    fun a ha => aMemO_2.2 fun O h1 h2 => aMemO_2.1 ha O (fun j => aMemO_2.1 (subalgebraExpSym j) O h1 h2) h2
  have bs := isTranscendenceBasisInProof M.basis subalgebraExpSym
  obtain ⟨evalEqZero_5, logHeightLeFinrank⟩ : ∃ evalEqZero_5 : subringInProof_12 T' →+* F, ∀ a, val evalEqZero_5 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have k1Impl : submoduleMatrix_5 T' ≤ submoduleMatrix_5 T := bMemSubmoduleMatrix fun j => aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem T) _
  have k2Impl : submoduleMatrix_5 T ≤ submoduleMatrix_5 ξ := bMemSubmoduleMatrix fun j => hDLeG j ▸ aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem ξ) _
  have wittVector_5 : ∀ i, b i ∈ submoduleMatrix_5 T' := Fin.cases (zero_mem _) fun j => div_mem (intermediateFieldSubsetAdjoinMem T' _) (natCast_mem _ _)
  have bN' := Bd.subringLinearMap n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, evalEqZero_5, N' ^ X * N, zMod_10, by omega, charpolyCarrier_2, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (logHeightLeFinrank _).trans (M.optionEquivLeftEqAeval i), fun j => ⟨_, ((onePointValuationBound j).comp (powBoundInProof X) monoMvPolynomial).mono (by omega)
      (((Bd.evalEqSuccAbove A).mul ((Bd.evalEqSuccAbove X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, eQImpl⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (evalIff n0 (powBoundInProof _) n2Impl ((h6Impl _ L T M.basis _ X _ (powBoundInProof X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Bd.evalEqSuccAbove X).mul ((Bd.evalEqSuccAbove _).pow le_rfl))).le (by omega))
  · have r1 := finrankBound_2 k1Impl (div_mem (intermediateFieldSubsetAdjoinMem T 0) (natCast_mem _ (e 0))) wittVector_5 eT (p := map (mvPolynomialInProof_8 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, q2Impl, coeff_C_of_ne_zero d0] at this
        simp [hValuePos_28] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aevalMemAdjoin _ wittVector_5 _) (by split_ifs; exacts [intermediateFieldSubsetAdjoinMem T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eVImpl).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [submoduleIdentity_23 k2Impl] at r2
    rw [submoduleIdentity_23 (k1Impl.trans k2Impl), ← IntermediateField.relfinrank_mul_relfinrank k1Impl k2Impl, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (q1Impl.trans_le instLogDetMax)))).trans (by omega)
  · have z1Impl : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at z1Impl
    have := M.indep _ ((sf.comp (powBoundInProof A) onePointValuationBound).mono (by omega) (((Bd.evalEqSuccAbove _).mul ((Bd.evalEqSuccAbove A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [logHeightLeFinrank]
      simp only [T', aevalIdentity_32, mvPolynomialIdentity_3 ev (aMembershipSubringMembershipMem T)])
    refine injectiveInProof_14 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end SiegelModularVarieties.IntegralClosureBounds
