module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.DecideEqFalseModEqSubModTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def zMod_145 (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have hvImpl : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [hvImpl, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem zModIdentity_221 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (zMod_145 N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem zModIdentity_350 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (zMod_145 N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def zMod_8 (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (zMod_145 N s p.1.2).1), (p.2, (zMod_145 N s p.1.2).2))
  invFun q := ((q.1.1, (zMod_145 N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem bifIdentity {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem addBound_128 (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : MixedSampleSpace → ZMod Q}
    {X : MixedSampleSpace → ZMod (N * s)} (h : IsUniformLocal (pairVariables B X)) :
    eventProbability (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (ExportDependsOnTheory.filterIdentityUnivGt h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' hzzImpl
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at hzzImpl
            obtain ⟨h2, h1⟩ := hzzImpl
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem binEntropyIdentity {e : MixedSampleSpace → Bool} (he : Loc e) : H e = Real.binEntropy (eventProbability fun ω => e ω = true) := by
  have hs := ExportDependsOnTheory.iccEqW he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem addIdentity_942 {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ : Type} [AddGroup Δ] (P : MixedSampleSpace → Γ)
    (B₂ : MixedSampleSpace → Δ) (g : Γ → Δ) : entropyFiltration W (pairVariables P B₂) = entropyFiltration W (pairVariables P fun o => B₂ o + g (P o)) := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem distLeMul_86 {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : MixedSampleSpace → Γ} {M M' : MixedSampleSpace → Δ} {e : MixedSampleSpace → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (entropyFiltration W (pairVariables P M')) (entropyFiltration W (pairVariables P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.evalEqZero he).rootSharpMordellConjecture fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (pairVariables P M') := hP.evalEqZero hM'
  have hA' : Loc (pairVariables P M) := hP.evalEqZero hM
  have f1 : IsDeterminedBy (pairVariables (pairVariables P M') (pairVariables P M)) (pairVariables (pairVariables P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : IsDeterminedBy (pairVariables (pairVariables P M') (pairVariables P M)) (pairVariables (pairVariables P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (pairVariables (pairVariables P M') (pairVariables P M)) - H (pairVariables P M) ≤ H e := by
    have := logIdentityCardBoundLe (hA'.evalEqZero he) f1
    have := addBound_24 hA' he
    linarith
  have e2 : H (pairVariables (pairVariables P M') (pairVariables P M)) - H (pairVariables P M') ≤ H e := by
    have := logIdentityCardBoundLe (hA.evalEqZero he) f2
    have := addBound_24 hA he
    linarith
  calc dist (entropyFiltration W (pairVariables P M')) (entropyFiltration W (pairVariables P M))
      ≤ √(H (pairVariables (pairVariables P M') (pairVariables P M)) - H (pairVariables P M)) +
          √(H (pairVariables (pairVariables P M') (pairVariables P M)) - H (pairVariables P M')) := dist_entropyFiltration_le_sqrt_condEntropy_add hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem zModLeMatrix_7 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (hqQ : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod (q₀ ^ m * s)} {B₂ : MixedSampleSpace → ZMod Q₂}
    (hu : IsUniformLocal (pairVariables (pairVariables B X) B₂)) (U : MixedSampleSpace → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : MixedSampleSpace → ZMod (q₀ ^ m)) (hValuationIdentity_3 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : MixedSampleSpace → ZMod Q₂, IsUniformLocal (pairVariables M X₀) ∧
      (∀ o, B₂ o + ((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, IsFixedByStabilizer (fun o => B₂ o + ((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ZMod Q₂)) y →
        conePairing y (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) B₂)) ≤
          conePairing y (entropyFiltration w.A.toGaussianGeometry M) + 2 * radius y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := indepIff.mp hu
  set L : MixedSampleSpace → ZMod Q₂ := fun o => B₂ o + ((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ZMod Q₂) with hLdef
  have hL : IsUniformLocal L ∧ Indep L (pairVariables B X) :=
    Indep.mvPolynomialDvdAeval hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, zMod_145 (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((zModIdentity_221 _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((zModIdentity_350 _ _ _).trans (hValuationIdentity_3 o).symm))
  have hsplit : IsUniformLocal (pairVariables (pairVariables B U) (pairVariables L X₀)) := by
    have h := ExportDependsOnTheory.submoduleIndep (indepIff.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (zMod_8 (q₀ ^ m) s Q Q₂)
    have he : (fun ω => zMod_8 (q₀ ^ m) s Q Q₂ (pairVariables (pairVariables B X) L ω)) = pairVariables (pairVariables B U) (pairVariables L X₀) := by
      funext o
      show ((B o, (zMod_145 (q₀ ^ m) s (X o)).1), (L o, (zMod_145 (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨hBUImpl, logInProof_160, hind⟩ := indepIff.mp hsplit
  obtain ⟨hValueNonneg_33, hIndepIff_11, hMulBound_39⟩ := indepIff.mp logInProof_160
  set M : MixedSampleSpace → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with hMdefImpl
  have hIndepIdentity_161 : IsUniformLocal M ∧ Indep M X₀ :=
    Indep.mvPolynomialDvdAeval hValueNonneg_33 hMulBound_39 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have hDecideEqFalse : IsDeterminedBy M (pairVariables L X₀) :=
    ExportDependsOnTheory.dependsOnGt (pairVariables L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, indepIff.mpr ⟨hIndepIdentity_161.1, hIndepIff_11, hIndepIdentity_161.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with hgdef
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with hCEqAdd
  set e : MixedSampleSpace → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with hedef
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, hValuationIdentity_3 o]; exact Nat.div_add_mod _ _
  have hMulEqOne_2 : ∀ o, (fun o => B₂ o + g (pairVariables B U o)) o = M o + c (e o) := by
    intro o
    have hValuationEqLtOfLeOfNe : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) hqQ
    have hs : (mvPolynomialPolynomial_2 B (lieLeNorm X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hValuationEqLtOfLeOfNe]
    have key := bifIdentity (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact hValuationEqLtOfLeOfNe)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have hLocIdentity_66 : Loc e := (hBUImpl.1.evalEqZero hIndepIff_11.1).rootSharpMordellConjecture (ExportDependsOnTheory.dependsOnGt (pairVariables (pairVariables B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := distLeMul_86 w.A.toGaussianGeometry (M' := fun o => B₂ o + g (pairVariables B U o)) hBUImpl.1 hIndepIdentity_161.1.1
    hLocIdentity_66 c hMulEqOne_2
  have hpr : eventProbability (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (addBound_128 (q₀ ^ m) hBX)
    refine ExportDependsOnTheory.propextSubmoduleEq fun ω => ?_
    simp only [hedef, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have idealAbsNorm_17 : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ eventProbability (fun ω => e ω = true) := ExportDependsOnTheory.valueNonneg_6 _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [binEntropyIdentity hLocIdentity_66]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans idealAbsNorm_17⟩ ⟨hp0.trans hpr, idealAbsNorm_17⟩ hpr
  have linearIndependentInProof_55 : Indep (pairVariables B U) M := hind.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hDecideEqFalse
  have prodMulDistribHprod : conePairing y (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) M)) = conePairing y (entropyFiltration w.A.toGaussianGeometry M) := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) linearIndependentInProof_55).1, matrixIdentity,
      IndepIsDenseTheory.matrixIdentity_51 hind (matrixCondition hBUImpl.1) (submoduleMatrix_3 hBUImpl.1) ((submoduleMatrix_3 hIndepIdentity_161.1.1).mono hDecideEqFalse)
        (hy.mono (ExportDependsOnTheory.submoduleInjective L X₀)), matrixIdentity]
  have habs := matrixLeDist_2 y (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) fun o => B₂ o + g (pairVariables B U o)))
    (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := valueNonneg y
  have h3 : radius y * dist (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) fun o => B₂ o + g (pairVariables B U o)))
      (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B U) M)) ≤
      2 * radius y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ radius y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [addIdentity_942 w.A.toGaussianGeometry (pairVariables B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end ArtinLSeries.MatrixDimDimData.DecideEqFalseModEqSubModTheory
