module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset Filter

private theorem mvPolynomialEqEval_32 (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (mvPolynomialInProof_217 f) = f.eval (x 0) := by
  rw [mvPolynomialInProof_217, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem iccIdentity_23 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem iccIdentity_17 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) : #(Icc a b) = #s := by
  classical
  simpa using iccIdentity_23 a b s hs (fun _ => True) (fun _ => True) (hP := inferInstance)
    (hQ := inferInstance) (fun _ => Iff.rfl)

private theorem unfoldIccIdentityEq (f : ℤ[X]) (q : ℕ) :
    mvRootCountMod (mvPolynomialInProof_217 f) q = rootCountMod f q := by
  unfold mvRootCountMod rootCountMod
  rw [iccIdentity_23 _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [mvPolynomialEqEval_32]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem unfoldMulOneEq (f : ℤ[X]) (k : ℕ) :
    mvPowerFreeDensity (mvPolynomialInProof_217 f) k = powerFreeDensity f k := by
  unfold mvPowerFreeDensity powerFreePartialProduct powerFreeLocalFactor powerFreeDensity
  simp only [unfoldIccIdentityEq, mul_one]

private theorem maxHX_2 (f : ℤ[X]) (hf : IocPrimeCondition f) :
    IccFilterIccCondition (mvPolynomialInProof_217 f) := by
  intro η hη δ hδ
  obtain ⟨z, X₀, hX⟩ := hf (η / 2) (by positivity) δ hδ
  refine ⟨z, max X₀ 2, fun X hX' a b hab => ?_⟩
  obtain ⟨ha, hb, hCardBound_12⟩ := hab 0
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX'
  have hPowEqRpowNonneg : 0 ≤ X ^ η := Real.rpow_nonneg (by linarith) _
  have hba : 0 ≤ b 0 - a 0 := by exact_mod_cast le_trans hPowEqRpowNonneg hCardBound_12
  set H : ℕ := (b 0 - (a 0 - 1)).toNat with hH
  have hRangeEqBy_9 : (H : ℤ) = b 0 - (a 0 - 1) := Int.toNat_of_nonneg (by omega)
  have hAddIdentity_285 : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hRangeEqBy_9
    push_cast at this
    linarith
  have hpowImpl : (X + 1) ^ (η / 2) ≤ X ^ η := by
    have hsq : (X ^ 2) ^ (η / 2) = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [← hsq]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
  have hcountImpl := hX (X + 1) (by linarith [le_max_left X₀ 2]) (a 0 - 1) H
    (by push_cast; linarith) (by push_cast; rw [hAddIdentity_285]; linarith)
    (by push_cast at hCardBound_12; rw [hAddIdentity_285]; linarith)
  have hs : ∀ m, m ∈ Ioc (a 0 - 1) (a 0 - 1 + H) ↔ a 0 ≤ m ∧ m ≤ b 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc a b) = H := by
    rw [iccIdentity_17 a b _ hs, Int.card_Ioc]
    omega
  unfold iccFilter
  rw [iccIdentity_23 a b _ hs _ (fun m => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m)
    (fun x => by rw [mvPolynomialEqEval_32]), hcard]
  exact hcountImpl

private theorem logBound_233 (η X₀ : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, X₀ ≤ 2 * (N : ℝ) ∧ (2 : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ (η / 2) :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_ge_atTop X₀).and
    (((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)

private theorem filterEventuallyAtTop_2 (f : ℤ[X]) (k : ℕ)
    (hF : RangeFilterIccCondition (mvPolynomialInProof_217 f) k) : RangeFilterCondition f k := by
  intro η hη δ hδ
  obtain ⟨X₀, hX⟩ := hF (η / 2) (by positivity) δ hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (logBound_233 η X₀ hη)
  refine ⟨N₀, fun N H hN hNsubH hHN => ?_⟩
  obtain ⟨coreInProof_93, hbig⟩ := hN₀ N hN
  have hPowIdentity_153 : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have inlInr : (0 : ℝ) ≤ N := N.cast_nonneg
  have ht1Impl : 1 ≤ (N : ℝ) ^ (η / 2) := by
    have : (0 : ℝ) < 2 ^ (η / 2) := by positivity
    linarith
  have hsq : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add' inlInr (by positivity)]
    ring_nf
  have hmul : (2 * (N : ℝ)) ^ (η / 2) = (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
    Real.mul_rpow (by norm_num) inlInr
  have hENNRealEqBy : IsWideBox (2 * (N : ℝ)) (η / 2) (fun _ : Fin 1 => (N : ℤ) + 1)
      (fun _ : Fin 1 => (N : ℤ) + H) := by
    intro i
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    push_cast
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right hbig (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ (η / 2))]
  have key := hX (2 * N) coreInProof_93 _ _ hENNRealEqBy
  have hs : ∀ m, m ∈ Ioc (N : ℤ) (N + H) ↔
      (fun _ : Fin 1 => (N : ℤ) + 1) 0 ≤ m ∧ m ≤ (fun _ : Fin 1 => (N : ℤ) + H) 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc (fun _ : Fin 1 => (N : ℤ) + 1) (fun _ => (N : ℤ) + H)) = H := by
    rw [iccIdentity_17 _ _ _ hs, Int.card_Ioc]
    omega
  unfold mvPowerFreeCount at key
  rw [iccIdentity_23 _ _ _ hs _ (fun m => IsPowerFree k (f.eval m))
    (fun x => by rw [mvPolynomialEqEval_32]), hcard,
    unfoldMulOneEq] at key
  exact key

theorem maxHX : MvPolynomialCondition_20 := fun f =>
  ⟨maxHX_2 f, fun k _ => filterEventuallyAtTop_2 f k⟩

end Corollaries
