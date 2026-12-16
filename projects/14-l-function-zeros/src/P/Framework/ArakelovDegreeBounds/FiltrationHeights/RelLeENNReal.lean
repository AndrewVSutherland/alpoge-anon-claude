module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ShiftAddBotMem
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem addBound_21 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (arithmeticAction M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem padicValIntBound {ℓ : ℕ} (hT : T.SubmoduleSystemSubCondition ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.scale (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.map_mem_C _ _ hSSIdentityMem
  rw [ht]
  refine (addBound_21 _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [hIdentity]; exact monoIdentity _ hY
    _ = T.scale (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.scale (padicValInt ℓ c) (T.o.pow κ) := (monotoneInProof _ hO hSSIdentityMem).2 (arithmeticActionSumMemLe _ T.o)

theorem relEqENNReal_5 (hI : T.IsPure I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.scale q I) + T.rel Y (T.scale q (T.o.pow ι)) = ENNReal.ofReal (q * T.localRank I) := by
  have hIcoInclusion : T.rel Y (T.scale q (T.o.pow ι)) = T.rel (Y ⊔ T.scale q I) (T.scale q I) := by
    rw [MeasuredSubmoduleSystem.relIdentity]
    refine MeasuredSubmoduleSystem.relIdentity_3 _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [hIcoInclusion, ← T.rel_add le_sup_right (sup_le hY (T.scale_le q hq I hI.1)), EvalIdentityCastNeZeroCondition.relEqENNReal_6 hI hq]

theorem relIdentity_28 (hI : T.IsPure I) (hI' : T.IsPure I') (hr : T.localRank I = T.localRank I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.scale q (T.o.pow ι) = Y' ⊔ T.scale q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.scale q I) = T.rel I' (Y' ⊔ T.scale q I') := by
  have e := relEqENNReal_5 hI hY hq
  have e' := relEqENNReal_5 hI' hY' hq
  rw [← MeasuredSubmoduleSystem.relIdentity _ Y, h, MeasuredSubmoduleSystem.relIdentity, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem relBound_18 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.scale (n * q) I) ≤ n * T.rel I (Y ⊔ T.scale q I) := by
  induction n with
  | zero => simp [sIdentity hI, T.rel_eq_zero_of_le le_sup_right]
  | succ n ih =>
    have hPadicValIntEqBy : T.scale q I ∈ T.C ι := T.scale_mem_C q I hI
    have hRangeBoundIdentity : T.rel (Y ⊔ T.scale (n * q) I) (Y ⊔ T.scale ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.scale q I) := by
      rw [MeasuredSubmoduleSystem.relIdentity_9 _ le_sup_left,
        ← relEqENNReal ((n : ℝ) * q) hI ((T.C ι).supClosed hY hPadicValIntEqBy),
        supMemHSEq _ hY hPadicValIntEqBy, show T.scale ((n + 1 : ℕ) * q) I = T.scale (n * q) (T.scale q I) by
          rw [← singleEqMul _ _ hI]; push_cast; ring_nf]
      exact MeasuredSubmoduleSystem.relBound _ _ (sup_le_sup_right (T.scale_le _ (by positivity) Y hY) _)
    refine (MeasuredSubmoduleSystem.relBound_2 _ _ _ _).trans ((add_le_add ih hRangeBoundIdentity).trans_eq ?_)
    push_cast; ring

theorem relLeENNReal_4 {H : ℕ → T.Sub ι} (pure : ∀ i, T.IsPure (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.scale q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.localRank (H 0)) ≤ ENNReal.ofReal (q * T.localRank (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.scale q (T.o.pow ι)) = ENNReal.ofReal (q * T.localRank (H n)) := by
      rw [← T.rel_inf, (pure n).2.2 q hq, EvalIdentityCastNeZeroCondition.relEqENNReal_6 (pure n) hq]
    have e := relEqENNReal_5 (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (MeasuredSubmoduleSystem.relBound_2 _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [MeasuredSubmoduleSystem.relIdentity, add_assoc]
    exact add_le_add (MeasuredSubmoduleSystem.relBound _ _ (sup_le le_sup_left (step n))) ih

end ArithmeticProofFramework.PadicValIntPureTheory
