module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section FiniteDimensionalSubalgebraCondition

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma vAddIdentity_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x * y) = vAdd w x + vAdd w y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_3 (x : K) (n : ℕ) : vAdd w (x ^ n) = n * vAdd w x := by
  simp [vAdd, WithZero.log_pow]

private lemma vAddIdentity_5 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    vAdd w (∏ i ∈ s, f i) = ∑ i ∈ s, vAdd w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vAdd]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, vAddIdentity_2 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end FiniteDimensionalSubalgebraCondition

private lemma jInvEqAlgebraMap {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

theorem numberFieldOfModuleFinite : CorollariesCondition_420 := by
  classical
  intro hzInProof_2 hRootHzero_2 skelInProof_8 iSupConstZero_2 hx'UInProof F _ _ W p L hΔ hp hp3 hfin hMem_20 hpL hL v hvImpl
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, hordImpl, hdvd⟩ := hRootHzero_2 F L v
  obtain ⟨E, ⟨hInjectiveEqSubtype_2, -⟩, hprodImpl⟩ := hx'UInProof F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine skelInProof_8 F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E hInjectiveEqSubtype_2]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    iSupConstZero_2 L (W.baseChange L) p (T u) hBaseChangeEqAlgebraMap hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = icoTwoCubic (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have hUnivIdentity_26 : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : icoTwoCubic _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact hzInProof_2 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using hprodImpl
  have kInProof (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * vAdd v (p : F)) +
      ∑ u ∈ univ.erase 0, vAdd w (ρ u) = 0 := by
    have := congrArg (vAdd w) hUnivIdentity_26
    have hAevalEqPow : vAdd w (p : L) = e * vAdd v (p : F) := by
      rw [← hordImpl, map_natCast]
    rw [vAddIdentity_2 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 kInProof),
      vAddIdentity_3, vAddIdentity_5 w _ _ kInProof, hAevalEqPow] at this
    simpa [Nat.cast_sub hp.one_le, vAdd] using this
  have hj : vAdd w (jInv (W.baseChange L)) = e * vAdd v (jInv W) := by
    rw [jInvEqAlgebraMap, hordImpl]
  have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd hMem_20))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    realInProof_45.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have hValuationLeOne_2 : vAdd w (jInv (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) hvImpl
  by_cases finsuppSingle_53 : ∃ u ∈ univ.erase 0, ¬ vAdd w (ρ u) ≤ (p - 1) * (e * vAdd v (jInv W))
  · obtain ⟨u, hu, hlt⟩ := finsuppSingle_53
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 hValuationLeOne_2
    rw [← hρ, hj] at h
    have hdivImpl : (p : ℤ) ∣ (p - 1) * (e * vAdd v (jInv W)) :=
      ⟨-vAdd w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases realInProof_45.dvd_or_dvd hdivImpl with h1 | h2
    · exact absurd h1 hpp
    · exact (realInProof_45.dvd_or_dvd h2).resolve_left hpe
  · push Not at finsuppSingle_53
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ finsuppSingle_53
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end Corollaries
