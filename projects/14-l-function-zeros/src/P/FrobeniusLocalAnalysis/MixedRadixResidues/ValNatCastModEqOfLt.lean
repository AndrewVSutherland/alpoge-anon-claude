module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem finrankBoundEqZMod_9 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold LocalResolutionData.finrankBound expIdentity_2
  change ((((E.w.linearIndependentMemSubmodule 1).repr (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold ZeroFreeHalfPlane.Field.lieLeNorm
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem rLePow_4 (E : LocalResolutionData L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hLoBound_3 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := E.logBound.1.2.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) hLoBound_3
  have ncardInProof_6 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
  have hPosOfMulPosRightIdentity : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hLogIdentity_35 : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) ncardInProof_6
    linarith
  have hupImpl : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.hPowBound_21
  have differentiableOnEqExp : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos hPosOfMulPosRightIdentity _) hupImpl
    rw [Real.log_pow, Real.log_mul hPosOfMulPosRightIdentity.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.hLogLeSqrt_2 hsq
  have hArithmeticIdentity : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have hLeInvMulIff : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hLeInvMulIff) (sub_nonneg.2 hLogIdentity_35)]
  have hPowEqLeTrans_7 : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have hPowEqPowLePowRight_6 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have hSumBoundLePow : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem cardLePow_81 (κ : ℕ) (E : LocalResolutionData L) (h : E.SubringLamCondition (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hArithmeticActionMemSubmodule : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hLoBound_3 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := E.logBound.1.2.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have logInProof_149 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hLoBound_3
  have hOneLeLo : 1 ≤ E.sc.lo := by nlinarith
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    unfold LocalResolutionData.Υ
    push_cast
    exact this
  have hPowEqPowLePowRight_11 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have hl2Impl : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have hOneLeIffNeZeroIdentity : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.mBound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have hPowEqLeTrans_11 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have hMulBound_29 : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have filterInProof_54 : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul hArithmeticActionMemSubmodule (le_trans logInProof_149 hPowEqPowLePowRight_11) (by nlinarith) (by linarith [inv_pos.2 filterInProof_54])
    rwa [← mul_assoc, inv_mul_cancel₀ filterInProof_54.ne', one_mul] at this
  have hPowEqPowPos_13 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hPowEqPowPos_13 (by positivity)]
  have hPowEqPowPos_26 : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [hPowEqPowPos_26]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) hPowEqLeTrans_11.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem toFunInvFunGt_6 {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, SubmoduleCondition_3 (f i)) :
    SubmoduleCondition_3 (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def zMod_244 (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem addLtMul_10 {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem zModGt_106 (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    SubmoduleCondition_3 (fun p : ZMod q × (ZMod m × ZMod M) => (zMod_244 m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (zMod_244 m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := addLtMul_10 hy ha
            have hvalImpl : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [zMod_244, hvalImpl, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [zMod_244, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have hvImpl : v.val < m := ZMod.val_lt v
          have hlt := addLtMul_10 hx hvImpl
          have hvalImpl : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have hdivImpl : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hvImpl, add_zero]
          have hmodImpl : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hvImpl]
          simp only [zMod_244, hx, ite_true] at hR
          simp only [hx, ite_true, hvalImpl, hlt, dite_true, hdivImpl]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (addLtMul_10 hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, hmodImpl]
        · simp only [zMod_244, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := addLtMul_10 hy ha
          have hvalImpl : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have hdivImpl : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, hvalImpl, hlt, ite_true, hdivImpl]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem expIdentityLeCard_15 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity D (q i)) (hX : IsUniformLocal fun o i => X i o) :
    ∃ ratFuncSubmodule_2 : ι → MixedSampleSpace → expIdentity D N, IsUniformLocal (fun o i => ratFuncSubmodule_2 i o) ∧
      ∀ i, eventProbability (fun o => ∃ j, (((ratFuncSubmodule_2 i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ι → D → ZMod m × ZMod M) hX.1
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o i => X i o) V) := indepIff.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, expIdentity D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have extInProof : IsUniformLocal (fun o => e (pairVariables (fun o i => X i o) V o)) := ExportDependsOnTheory.submoduleIndep pairInProof_27 e
  have hU2Impl := extInProof.comp (toFunInvFunGt_6 (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (zMod_244 m (q i) p.1 p.2.1, p.2.2))
    (fun i => zModGt_106 m (q i) M))
  let polynomialEqMvPolynomial : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have hNormLeExp := ExportDependsOnTheory.submoduleIndep hU2Impl polynomialEqMvPolynomial
  obtain ⟨hR, hclosedInProof_4⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 (D := ι × D) (k := m) (M := M)
    (fun o k => zMod_244 m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) hNormLeExp
  refine ⟨fun i o j => (((zMod_244 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), ExportDependsOnTheory.submoduleIndep hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have hDegreeOfNeZero : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : eventProbability (fun o => ∃ j, (((((zMod_244 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      eventProbability (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [hclosedInProof_4 o (i, j)]
    simp only [zMod_244, hlt, ite_true]
  have hunion : eventProbability (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, eventProbability (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold ArithmeticProofFramework.ResidueGeometry.eventProbability
    have hsetImpl : {ω : MixedSampleSpace | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : MixedSampleSpace | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [hsetImpl]
    exact measureReal_iUnion_fintype_le _
  have singleInProof_50 : IsUniformLocal (X i) := (iffCardSubmoduleIndep.1 hX).1 i
  have honeImpl : ∀ j : D, eventProbability (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have hEvalAddMonoidHomIdentity := singleInProof_50.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : eventProbability (fun o => m * (q i / m) ≤ (X i o j).val) =
        ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      ExportDependsOnTheory.filterIdentityUnivGt hEvalAddMonoidHomIdentity (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => honeImpl j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem finsuppIdentity : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.LocalResolutionDataCondition X →
      E.LocalResolutionDataCondition W →
      ∃ (ratFuncSubmodule_2 : ι → MixedSampleSpace → expIdentity E.w.D (topInProof_23 E 2)) (D : ι → MixedSampleSpace → expIdentity E.w.D (topInProof_23 E 3))
        (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
        E.LocalResolutionDataCondition ratFuncSubmodule_2 ∧ (∀ i, eventProbability (fun ω => E.finrankBound r (ratFuncSubmodule_2 i) ω ≠ E.finrankBound r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.LocalResolutionDataCondition D ∧ IsUniformLocal (fun ω => ((fun i => ratFuncSubmodule_2 i ω), (fun i => D i ω))) ∧
        IsUniformLocal (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        IsUniformLocal (fun ω => ((fun i => ratFuncSubmodule_2 i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        ArithmeticProofFramework.ResidueGeometry.Indep (fun ω => ((fun i => ratFuncSubmodule_2 i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have primeInProof_32 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ topInProof_23 E 2 := pow_dvd_pow _ (rLePow_4 E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have hLtOfLtOfLeIdentity_6 : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨ratFuncSubmodule_2, hMvPolynomialIdentity_7, hagImpl⟩ := expIdentityLeCard_15 (E.P ^ r) (topInProof_23 E 2) hdvd q X hX
  obtain ⟨SubDegCondition, hI1⟩ := hMvPolynomialIdentity_7.1
  obtain ⟨countInProof, hI2⟩ := hW.1
  have pairInProof_27 : DependsOn (fun ω => ((fun i => ratFuncSubmodule_2 i ω), (fun i => W i ω))) ((SubDegCondition ∪ countInProof : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have hDerivativeIdentity_3 : DependsOn (fun ω i => ratFuncSubmodule_2 i ω) ((SubDegCondition ∪ countInProof : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun x y h => congrArg Prod.fst (pairInProof_27 h)
  obtain ⟨hMulEqZero_2, J, hIJ, realInProof_52, hValNatCast_2⟩ :=
    ArithmeticProofFramework.ResidueGeometry.finsuppIdentity ((ι → expIdentity E.w.D (topInProof_23 E 3)) × (ι → expIdentity E.w.D (E.localResolutionData r))) (SubDegCondition ∪ countInProof)
  have hDependsOnIdentity_17 : DependsOn hMulEqZero_2 (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hValNatCast_2
  have hDd : DependsOn (fun ω i => (hMulEqZero_2 ω).1 i) (J : Set MixedAlphabetIndex) := fun x y h => congrArg Prod.fst (hDependsOnIdentity_17 h)
  have hValNatCast : IsUniformLocal (pairVariables (fun ω i => (hMulEqZero_2 ω).1 i) (fun ω i => (hMulEqZero_2 ω).2 i)) := realInProof_52
  have hValuationEqOne : IsUniformLocal (fun ω i => (hMulEqZero_2 ω).1 i) := (indepIff.1 hValNatCast).1
  refine ⟨ratFuncSubmodule_2, fun i ω => (hMulEqZero_2 ω).1 i, fun i ω => (hMulEqZero_2 ω).2 i, hMvPolynomialIdentity_7, fun i => ?_, hValuationEqOne,
    indepIff.2 ⟨hMvPolynomialIdentity_7, hValuationEqOne, indepInProof hDerivativeIdentity_3 hDd hIJ⟩, hValNatCast,
    indepIff.2 ⟨hMvPolynomialIdentity_7, hValNatCast, indepInProof hDerivativeIdentity_3 hDependsOnIdentity_17 hIJ⟩, indepInProof pairInProof_27 hDd hIJ⟩
  have hsub : eventProbability (fun ω => E.finrankBound r (ratFuncSubmodule_2 i) ω ≠ E.finrankBound r (X i) ω) ≤
      eventProbability (fun o => ∃ j, (((ratFuncSubmodule_2 i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [finrankBoundEqZMod_9, finrankBoundEqZMod_9]; exact hn j)
  have hDegreeOfNeZero : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have hCastPosIdentity : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hPowEqPowPos_13 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast hLtOfLtOfLeIdentity_6
  have hdivImpl : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hCastPosIdentity hPowEqPowPos_13]
    push_cast
    have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hDegreeOfNeZero hd0Impl]
  calc _ ≤ _ := hsub
    _ ≤ _ := hagImpl i
    _ ≤ _ := hdivImpl
    _ ≤ _ := cardLePow_81 κ E hE

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
